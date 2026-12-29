import Lean
import CosmicCovenant
import Tests.KernelTests
import Tests.SandpileTests
import Tests.ReportNumerals

/-!
# Audit

Three checks on the library and its tests. If one fails, so does the build. They go by module and
not by name, so private theorems, generated lemmas and odd names are covered like the rest.

1. **Sources.** Every file in `CosmicCovenant/` and `Tests/` is imported here, unless it holds
   nothing but `#check`s.
2. **Axioms.** Every declaration depends at most on `propext` and `Quot.sound`. That rules out
   `Classical.choice`, `sorry` (`sorryAx`) and `native_decide`.
3. **Kernel.** Every declaration is type-checked once more, on top of nothing but Lean's `Init`.
   This finds one that was added with the kernel switched off (`debug.skipKernelTC`). It is the
   same kernel, so it is no second opinion on the kernel.

An `example` leaves nothing in a compiled module for checks 2 and 3 to look at. So every file that
has one is compiled once more here, with each `example` turned into a definition named after its
file and line, and the two checks are made on what that file then declares (the kernel check on top
of the modules the file imports).

`lake` runs this file again only when a module it imports has changed as compiled. A new `example`
or a file that nothing imports need not change one, and then an incremental build repeats the old
result. A build from scratch runs all three checks.

Checks 2 and 3 skip `unsafe` and `partial` declarations, such as the compiled code that Lean 4.14
stores next to a definition. The kernel lets no theorem use one.
-/

open Lean

namespace Tests.Audit

/-- All but the `unsafe` and `partial` declarations of a list. -/
def checked (cs : List (Name × ConstantInfo)) : List (Name × ConstantInfo) :=
  cs.filter fun (_, ci) => !ci.isUnsafe && !ci.isPartial

/-- What the library and its tests declare: everything outside Lean's own modules. -/
def declarations (env : Environment) : List (Name × ConstantInfo) :=
  checked <| env.constants.map₁.toList.filter fun (n, _) =>
    (env.getModuleIdxFor? n).any fun i =>
      ![`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot

local instance : MonadEnv (StateM Environment) := ⟨get, modify⟩

/-- The axioms behind `n` that are not allowed. -/
def forbidden (env : Environment) (n : Name) : Array Name :=
  (Id.run <| (collectAxioms n : StateM Environment (Array Name)).run' env).filter
    fun a => a != ``propext && a != ``Quot.sound

/-- Is the first word of this line `example`? -/
def isExample (line : String) : Bool :=
  (line.splitOn " ").find? (· != "") matches some "example" | some "example:"

/-- The name given to the `example` on line `n` of the file `label`. -/
def exampleName (label : String) (n : Nat) : String := s!"example at {label}:{n}"

/-- Was this name given to an `example`? -/
def isExampleName : Name → Bool
  | .str _ s => s.startsWith "example at "
  | _ => false

/-- Compile the lines of a Lean file once more, each `example` turned into a definition called
    `exampleName`. Gives the environment before the first declaration and after the last. -/
def compileNamed (label : String) (module : Name) (lines : Array String) (opts : Options) :
    IO (Environment × Environment) := do
  let mut text := ""
  let mut n := 0
  for l in lines do
    n := n + 1
    match l.splitOn "example" with
    | before :: rest@(_ :: _) =>
        if isExample l then
          text := text ++ before ++ s!"def «{exampleName label n}»" ++ "example".intercalate rest
        else
          text := text ++ l
    | _ => text := text ++ l
    text := text ++ "\n"
  let ctx := Parser.mkInputContext text label
  let (header, parserState, messages) ← Parser.parseHeader ctx
  -- Lean 4.36 wants this said before it loads the notations of imported modules once more. It
  -- lets `initialize` commands of the imported modules run; the library has none.
  unsafe enableInitializersExecution
  let (before, messages) ← Elab.processHeader header opts messages ctx
  let state ← Elab.IO.processCommands ctx parserState
    (Elab.Command.mkState (before.setMainModule module) {} opts)
  let mut errors : Array String := #[]
  for m in messages.toList ++ state.commandState.messages.toList do
    if m.severity matches .error then errors := errors.push (← m.toString)
  unless errors.isEmpty do
    throw <| IO.userError s!"{label} does not compile once more with its examples named: {errors}"
  if state.commands.any fun c => (c.find? (·.isOfKind ``Parser.Command.example)).isSome then
    throw <| IO.userError s!"{label}: begin the line with the word `example`, or give it a \
      name; as it is written the audit cannot see it"
  return (before, state.commandState.env)

set_option linter.deprecated false in -- `replay` has moved to `Kernel.Environment` in Lean 4.36
#eval show CoreM Unit from do
  let env ← getEnv
  let opts := (← getOptions).setBool `Elab.async false
  -- 1. Sources. A file with an `example` is compiled once more.
  let file : System.FilePath := ← getFileName
  let root := (file.parent.bind (·.parent)).getD "."
  let imported := env.header.moduleNames.push `Tests.Audit
  let mut notImported : Array System.FilePath := #[]
  let mut again : Array (Environment × Environment) := #[]
  for dir in ["CosmicCovenant", "Tests"] do
    for f in ← (root / dir).walkDir do
      unless f.extension == some "lean" do continue
      let lines ← IO.FS.lines f
      let path := (f.withExtension "").components.drop root.components.length
      let module := path.foldl Name.mkStr .anonymous
      let onlyChecks := lines.all fun l =>
        l.isEmpty || ["--", "/-!", "import ", "#check "].any (·.isPrefixOf l)
      unless imported.contains module || onlyChecks do notImported := notImported.push f
      if lines.any isExample then
        again := again.push (← compileNamed ("/".intercalate path ++ ".lean") module lines opts)
  unless notImported.isEmpty do throwError "not imported by the audit: {notImported}"
  -- 2. Axioms.
  let mut theorems := 0
  let mut definitions := 0
  let mut examples := 0
  let mut bad : Array (Name × Name) := #[]
  for (n, ci) in declarations env do
    if ci matches .thmInfo _ then theorems := theorems + 1
    if ci matches .defnInfo _ then definitions := definitions + 1
    bad := bad ++ (forbidden env n).map (n, ·)
  for (_, after) in again do
    for (n, _) in checked after.constants.map₂.toList do
      if isExampleName n then examples := examples + 1
      bad := bad ++ (forbidden after n).map (n, ·)
  unless bad.isEmpty do throwError "forbidden axioms, as (declaration, axiom): {bad}"
  if theorems = 0 then throwError "nothing was audited"
  -- 3. Kernel.
  let init ← importModules #[{ module := `Init }] {}
  discard <| init.replay (.ofList (declarations env))
  for (before, after) in again do
    discard <| before.replay (.ofList (checked after.constants.map₂.toList))
  -- The checks can fail. Excluded middle does not pass check 2, as a theorem or in an `example`.
  unless forbidden env ``Classical.em == #[``Classical.choice] do
    throwError "excluded middle passed the audit"
  let (_, nowhere) ← compileNamed "nowhere" `Nowhere
    #["example (p : Prop) : p ∨ ¬p := Classical.em p"] opts
  unless forbidden nowhere (Name.mkSimple (exampleName "nowhere" 1)) == #[``Classical.choice] do
    throwError "excluded middle in an `example` passed the audit"
  -- The kernel does not take `True.intro` for a proof of `False`.
  let wrong : TheoremVal :=
    { name := `wrong, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  if (← (init.replay (.ofList [(`wrong, .thmInfo wrong)])).toBaseIO) matches .ok _ then
    throwError "`True.intro` passed as a proof of `False`"
  IO.println s!"audited declarations: {theorems} theorems, {definitions} definitions, \
    {examples} examples (tests, private and generated ones included)"

end Tests.Audit

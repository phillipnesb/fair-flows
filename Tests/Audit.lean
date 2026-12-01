import Lean
import CosmicCovenant
import Tests.KernelTests

/-!
# Axiom audit (fails the build on any non-standard axiom)

Every user-facing declaration whose name begins with `CosmicCovenant` may depend only on
`propext` and `Quot.sound` (private and compiler-generated auxiliaries are covered through
the declarations that use them). In particular `Classical.choice`, `sorryAx` and
`Lean.ofReduceBool` are rejected.
-/

open Lean

/-- info: audit passed -/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  let mut theorems : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    -- Compiler-generated auxiliaries (`_cstage1`, `_spec_1`, …) are code, not proofs.
    if (`CosmicCovenant).isPrefixOf n && !n.isInternal then
      if ci matches .thmInfo _ then
        theorems := theorems + 1
      for a in ← collectAxioms n do
        unless a == ``propext || a == ``Quot.sound do
          bad := bad.push (n, a)
  if !bad.isEmpty then
    throwError m!"forbidden axioms: {bad}"
  if theorems < 440 then
    throwError m!"too few theorems audited: {theorems}"
  IO.println "audit passed"

#eval show CoreM Unit from do
  let env ← getEnv
  let mut theorems : Nat := 0
  let mut defs : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    if (`CosmicCovenant).isPrefixOf n && !n.isInternal then
      match ci with
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ => defs := defs + 1
      | _ => pure ()
  IO.println s!"audited declarations: {theorems} theorems, {defs} definitions"

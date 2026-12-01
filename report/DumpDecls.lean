import CosmicCovenant
import Lean
open Lean Meta

/-! Dump every `CosmicCovenant` declaration (name, module, kind, docstring, statement) as JSON
lines to `report/build/decls.jsonl`, for the report's catalogue and coverage check. -/

#eval show MetaM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if !(`CosmicCovenant).isPrefixOf n || n.isInternal then continue
    let some mod := env.getModuleIdxFor? n | continue
    let modName := env.allImportedModuleNames[mod.toNat]!
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "ax" | _ => "other"
    if kind == "ctor" || kind == "rec" then continue
    let doc := (← findDocString? env n).getD ""
    let ty ← ppExpr ci.type
    let j := Json.mkObj [("name", toJson n.toString), ("module", toJson modName.toString),
      ("kind", toJson kind), ("doc", toJson doc), ("type", toJson (toString ty))]
    out := out.push j.compress
  IO.FS.createDirAll "report/build"
  IO.FS.writeFile "report/build/decls.jsonl" (String.intercalate "\n" out.toList)

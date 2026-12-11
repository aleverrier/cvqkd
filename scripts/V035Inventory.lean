import CVQKD.V035
import Lean

/-! Audit tooling only. The driver replaces the first import with its exact
target and checks every project module path against the fresh source receipt. -/
open Lean Elab Command
set_option maxHeartbeats 100000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut entries : Array String := #[]
  for modName in env.header.moduleNames do
    let some idx := env.getModuleIdx? modName | throwError "Module disappeared: {modName}"
    let privateLoaded := env.header.modules[idx]?.any (·.importAll)
    let path ← findOLean modName
    entries := entries.push s!"V035_MODULE\t{modName}\t{path}\t{privateLoaded}"
    if (`CVQKD).isPrefixOf modName && !privateLoaded then
      throwError "Private project facet not imported: {modName}"
  for (name, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx]!
      if (`CVQKD).isPrefixOf modName then
        let kind := match ci with
          | .axiomInfo _ => "axiom"
          | .defnInfo _ => "definition"
          | .thmInfo _ => "theorem"
          | .opaqueInfo _ => "opaque"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .quotInfo _ => "quotient_primitive"
        let publicName := !name.isInternal && !isPrivateName name
        entries := entries.push
          s!"V035_DECL\t{modName}\t{name}\t{kind}\t{publicName}\t{ci.isUnsafe}\t{ci.isPartial}"
  for entry in entries.qsort (· < ·) do logInfo entry
  logInfo "V035_INVENTORY_COMPLETE"

import CVQKD.V035
import Lean

/-! Every declaration in the explicitly selected new/changed source modules
gets its full elaborated type. Ordinary notation is retained, with all proof
arguments printed; the driver rejects any pretty-printer ellipsis. -/
set_option autoImplicit false
set_option pp.universes true
set_option pp.explicit false
set_option pp.fullNames true
set_option pp.privateNames true
set_option pp.proofs true
set_option pp.piBinderTypes true
set_option pp.maxSteps 100000000
set_option format.width 120
set_option maxHeartbeats 100000000
open Lean Elab Command
run_cmd do
  let some moduleFile ← IO.getEnv "CVQKD_V035_TYPE_MODULES" |
    throwError "Missing explicit new/changed module list"
  let moduleText ← IO.FS.readFile moduleFile
  let selected := (moduleText.splitOn "\n").filterMap fun line =>
    let s := line.trimAscii.toString
    if s.isEmpty then none else some s.toName
  let env := (← getEnv).setExporting false
  for modName in selected do
    unless (env.getModuleIdx? modName).isSome do
      throwError "Selected type module is not imported: {modName}"
  let mut names : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if selected.contains env.header.moduleNames[idx]! then names := names.push name
  for name in names.qsort (fun a b => a.toString < b.toString) do
    logInfo s!"V035_TYPE_BEGIN\t{name}"
    elabCommand (← `(command| #check $(mkCIdent name)))
    logInfo s!"V035_TYPE_END\t{name}"
  logInfo s!"V035_TYPES_COMPLETE\t{names.size}"

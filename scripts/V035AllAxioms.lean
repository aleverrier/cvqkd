import CVQKD.V035
import Lean

/-! Actual #print axioms for every imported project-owned declaration,
including private/generated helpers and namespaces outside CVQKD. These
ordinary reports remain diagnostic beside the complete expression-graph audit. -/
open Lean Elab Command
set_option maxHeartbeats 100000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut names : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if (`CVQKD).isPrefixOf env.header.moduleNames[idx]! then
        names := names.push name
  for name in names.qsort (fun a b => a.toString < b.toString) do
    elabCommand (← `(command| #print axioms $(mkCIdent name)))
  logInfo s!"V035_AXIOMS_COMPLETE\t{names.size}"

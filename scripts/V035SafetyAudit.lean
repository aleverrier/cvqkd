import CVQKD.V035
import Lean

/-! ProjectSafetyAudit adapted to the explicit target. Runtime helpers remain
inventoried but cannot occur in any safe project's complete logical closure.
The recursor-rule and projection edges agree with the expression exporter. -/
open Lean Elab Command
set_option maxHeartbeats 100000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  let mut runtime : Array Name := #[]
  for (name, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if (`CVQKD).isPrefixOf env.header.moduleNames[idx]! then
        if ci.isUnsafe || ci.isPartial then runtime := runtime.push name
        else roots := roots.push name
  for name in runtime.qsort Name.lt do
    let some base := Compiler.isUnsafeRecName? name |
      throwError "Unclassified unsafe/partial project declaration: {name}"
    let some ci := env.find? base | throwError "Missing safe origin for runtime helper: {name}"
    if ci.isUnsafe || ci.isPartial then throwError "Runtime helper origin is not safe: {base}"
    logInfo s!"COMPILER_RUNTIME_HELPER\t{name}\t{base}"
  let mut pending := roots
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      let some ci := env.find? name | throwError "Missing logical dependency: {name}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial declaration in project logical closure: {name}"
      let expressions := #[ci.type] ++ (ci.value? (allowOpaque := true)).toArray ++
        (match ci with | .recInfo v => v.rules.toArray.map (·.rhs) | _ => #[])
      for expression in expressions do
        if expression.hasFVar || expression.hasMVar then
          throwError "Incomplete compiled expression: {name}"
        let refs ← IO.mkRef ({} : NameSet)
        expression.forEach fun sub => do
          match sub with
          | .const n _ | .proj n _ _ => refs.modify (·.insert n)
          | _ => pure ()
        pending := pending ++ (← refs.get).toArray
      if let .inductInfo info := ci then pending := pending ++ info.ctors.toArray
  logInfo s!"PROJECT_SAFETY_PASSED\t{roots.size}\t{runtime.size}\t{visited.size}"

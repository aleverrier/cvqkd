import Lean

/-! Diagnostic tooling, outside the certified library. This deliberately avoids
Lean's persistent per-declaration axiom cache. It uses the dependency rules in
the pinned Lean.Util.CollectAxioms, with one global visited set per root, so an
inductive/constructor cycle cannot memoize an incomplete intermediate result.
The compiler and mathematical sources are unchanged. -/
open Lean

namespace ProofAuditAxioms

/-- The complete expression walk used by Export.lean, including projections.
No persistent axiom cache participates in dependency discovery. -/
def expressionRefs (e : Expr) : IO (Array Name) := do
  if e.hasFVar || e.hasMVar then
    throw <| IO.userError "Incomplete compiled expression: free/metavariables"
  let refs ← IO.mkRef ({} : NameSet)
  e.forEach fun sub => do
    match sub with
    | .const n _ | .proj n _ _ => refs.modify (·.insert n)
    | _ => pure ()
  return (← refs.get).toArray.qsort Name.lt

/-- Read types, actual proof/value bodies, recursor rules and constructor
registration. Inductive cycles are resolved downstream by graph.py's SCC
fixed point, or by the per-root visited set below. -/
def dependencies (ci : ConstantInfo) : IO (Array Name × Array Name × Array Name) := do
  let td ← expressionRefs ci.type
  let mut vd := #[]
  match ci with
  | .defnInfo v => vd ← expressionRefs v.value
  | .thmInfo v => vd ← expressionRefs v.value
  | .opaqueInfo v => vd ← expressionRefs v.value
  | .recInfo v =>
    for rule in v.rules do vd := vd ++ (← expressionRefs rule.rhs)
  | _ => pure ()
  let structural := match ci with
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  return (td, vd, structural)

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient_primitive"

structure WalkState where
  seen : NameSet := {}
  axioms : NameSet := {}

partial def visit (env : Environment) (name : Name) : StateT WalkState IO Unit := do
  if (← get).seen.contains name then return
  modify fun s => { s with seen := s.seen.insert name }
  let some ci := env.checked.get.find? name |
    throw <| IO.userError s!"Missing declaration: {name}"
  if let .axiomInfo _ := ci then
    modify fun s => { s with axioms := s.axioms.insert name }
  let (td, vd, structural) ← dependencies ci
  (td ++ vd ++ structural).forM (visit env)

def audit (env : Environment) (name : Name) : IO Json := do
  unless env.contains name do throw <| IO.userError s!"Missing declaration: {name}"
  let (_, s) ← (visit env name).run {}
  let reported ← (collectAxioms name : CoreM (Array Name)).toIO
    { fileName := "AxiomAudit.lean", fileMap := default } { env := env }
  let actual := s.axioms.toArray.qsort Name.lt
  return Json.mkObj [
    ("name", toJson name.toString),
    ("cache_free_axioms", toJson (actual.map Name.toString)),
    ("lean_reported_axioms", toJson (reported.1.map Name.toString)),
    ("visited_declarations", toJson s.seen.size)]

/-- Compact normal-verification export. Project ownership is supplied by the
exact source-module inventory and independently checked against compiled paths
by the policy consumer. Namespace spelling never selects declarations. -/
def exportInventory (env : Environment) (projectModules roots : Array Name)
    (out : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk out .write
  let emit (j : Json) := h.putStrLn j.compress
  emit <| Json.mkObj [("record", toJson "header"), ("schema", toJson 1),
    ("roots", toJson (roots.map Name.toString)),
    ("project_modules", toJson (projectModules.map Name.toString))]
  for m in projectModules do
    unless env.getModuleIdx? m |>.isSome do
      throw <| IO.userError s!"Missing project module: {m}"
  for root in roots do
    unless (env.checked.get.find? root).isSome do
      throw <| IO.userError s!"Missing requested declaration: {root}"
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless env.header.modules[i]!.importAll do
      throw <| IO.userError s!"Private facet not loaded: {modName}"
    emit <| Json.mkObj [("record", toJson "module"), ("name", toJson modName.toString),
      ("olean_path", toJson (← findOLean modName).toString), ("private_loaded", toJson true)]
  let mut projectNames : Array Name := #[]
  for (n, _) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      if projectModules.contains env.header.moduleNames[i]! then
        projectNames := projectNames.push n
  for n in projectNames.qsort Name.lt do
    emit <| Json.mkObj [("record", toJson "project_declaration"), ("name", toJson n.toString)]
  let mut pending := roots ++ projectNames
  let mut visited : NameSet := {}
  let started ← IO.monoMsNow
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless visited.contains n do
      visited := visited.insert n
      let some ci := env.checked.get.find? n |
        throw <| IO.userError s!"Missing dependency: {n}"
      let (td, vd, structural) ← dependencies ci
      let reported ← (collectAxioms n : CoreM (Array Name)).toIO
        { fileName := "AxiomAudit.lean", fileMap := default } { env := env }
      emit <| Json.mkObj [("record", toJson "declaration"), ("name", toJson n.toString),
        ("module", toJson ((env.getModuleIdxFor? n).map
          (fun i => env.header.moduleNames[i]!.toString))),
        ("kind", toJson (kind ci)), ("type_dependencies", toJson (td.map Name.toString)),
        ("value_dependencies", toJson (vd.map Name.toString)),
        ("structural_dependencies", toJson (structural.map Name.toString)),
        ("lean_reported_axioms", toJson (reported.1.map Name.toString)),
        ("extraction_status", toJson "complete")]
      pending := pending ++ td ++ vd ++ structural
      if visited.size % 5000 == 0 then
        h.flush
        IO.println s!"Axiom inventory: {visited.size} declarations; {pending.size} pending; {((← IO.monoMsNow)-started)/1000}s elapsed"
  emit <| Json.mkObj [("record", toJson "footer"), ("status", toJson "complete"),
    ("declarations", toJson visited.size), ("project_declarations", toJson projectNames.size)]
  h.flush

def readNames (path : System.FilePath) : IO (Array Name) := do
  let mut names := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.isEmpty do
      let name := line.toName
      if name.isAnonymous then throw <| IO.userError s!"Invalid declaration name: {line}"
      names := names.push name
  return names

/-- These inputs are dotted filesystem components, not Lean name literals.
Hyphens in a directory name are literal string components. In particular,
`String.toName` would silently turn an unquoted hyphenated path into anonymous. -/
def readModuleNames (path : System.FilePath) : IO (Array Name) := do
  let mut names := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.isEmpty do
      let parts := line.splitOn "."
      if parts.any String.isEmpty then throw <| IO.userError s!"Invalid module path: {line}"
      names := names.push (parts.foldl Name.str Name.anonymous)
  return names

end ProofAuditAxioms

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if let ["--graph", moduleFile, projectFile, rootFile, output] := args then
    let imports ← ProofAuditAxioms.readModuleNames moduleFile
    let env ← importModules (imports.map fun n => { module := n, importAll := true })
      {} (loadExts := true) (level := .private)
    ProofAuditAxioms.exportInventory (env.setExporting false)
      (← ProofAuditAxioms.readModuleNames projectFile) (← ProofAuditAxioms.readNames rootFile) output
    return 0
  let moduleName :: roots := args |
    throw <| IO.userError "Usage: lean --run AxiomAudit.lean MODULE ROOT...; or --graph MODULES PROJECT_MODULES ROOTS OUTPUT"
  let env ← importModules #[{ module := moduleName.toName, importAll := true }]
    {} (loadExts := true) (level := .private)
  for root in roots do
    IO.println (← ProofAuditAxioms.audit (env.setExporting false) root.toName).compress
  return 0

#!/usr/bin/env python3
"""Authoritative axiom policy from complete compiled expressions, without caches.

Reuses proof-explorer/AxiomAudit.lean and graph.py's SCC fixed point. This is
reporting/verification tooling, never a certified mathematical dependency.
Cached inventories are retained as diagnostics and never exempt a source.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools/proof-explorer"))
from graph import axiom_closures, read_rows, write_gzip, json_bytes

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def validate(rows, expected, project_module_paths, allowed=frozenset(ALLOWED)):
    """Fail closed on truncation, coverage, provenance, references and policy."""
    if (not rows or rows[0].get("record") != "header" or
            rows[0].get("schema") != 1 or rows[-1].get("record") != "footer" or
            rows[-1].get("status") != "complete"):
        raise ValueError("Incomplete axiom extraction")
    if any(r.get("record") not in {"header", "module", "project_declaration",
                                    "declaration", "footer"} for r in rows):
        raise ValueError("Unexpected extraction record or extraction failure")
    if sum(r["record"] == "header" for r in rows) != 1 or sum(r["record"] == "footer" for r in rows) != 1:
        raise ValueError("Duplicated extraction boundary")
    roots = set().union(*(set(expected[k]) for k in ("project", "imported", "reviewed")))
    if len(rows[0]["roots"]) != len(set(rows[0]["roots"])) or set(rows[0]["roots"]) != roots:
        raise ValueError("Requested root coverage differs from the exact registry")
    project_modules = rows[0]["project_modules"]
    if len(project_modules) != len(set(project_modules)) or set(project_modules) != set(project_module_paths):
        raise ValueError("Project source/module coverage differs")
    modules, nodes, inventory = {}, {}, []
    for row in rows[1:-1]:
        if row["record"] == "module":
            if row["name"] in modules or row.get("private_loaded") is not True:
                raise ValueError("Duplicate module or missing private facet")
            modules[row["name"]] = row
        elif row["record"] == "project_declaration":
            inventory.append(row["name"])
        elif row["record"] == "declaration":
            required = {"name", "module", "kind", "type_dependencies", "value_dependencies",
                        "structural_dependencies", "lean_reported_axioms", "extraction_status"}
            if not required <= row.keys() or row["extraction_status"] != "complete":
                raise ValueError("Incomplete declaration expression extraction")
            if row["name"] in nodes:
                raise ValueError("Duplicate declaration")
            nodes[row["name"]] = row
    if len(nodes) != rows[-1]["declarations"] or len(inventory) != rows[-1]["project_declarations"]:
        raise ValueError("Incomplete extraction counts")
    if len(inventory) != len(set(inventory)) or set(inventory) != set(expected["project"]):
        raise ValueError("Complete module-owned inventory differs from exact project registry")
    if not roots <= nodes.keys():
        raise ValueError(f"Missing requested declarations: {sorted(roots - nodes.keys())[:8]}")
    for module, path in project_module_paths.items():
        if module not in modules or Path(modules[module]["olean_path"]).resolve() != Path(path).resolve():
            raise ValueError(f"Incorrect compiled package origin: {module}")
    owned = {name for name, row in nodes.items() if row["module"] in project_module_paths}
    if owned != set(inventory):
        raise ValueError("Module/package-owned declarations omitted from coverage")
    adj = {}
    for name, row in nodes.items():
        if row["module"] not in modules:
            raise ValueError(f"Missing declaration module metadata: {name}")
        if row["kind"] not in {"axiom", "definition", "theorem", "opaque", "inductive",
                               "constructor", "recursor", "quotient_primitive"}:
            raise ValueError(f"Unknown compiled declaration kind: {name}")
        fields = ("type_dependencies", "value_dependencies", "structural_dependencies", "lean_reported_axioms")
        if any(not isinstance(row[k], list) or any(not isinstance(x, str) for x in row[k]) for k in fields):
            raise ValueError(f"Malformed dependency lists: {name}")
        adj[name] = sorted(set(row["type_dependencies"] + row["value_dependencies"] + row["structural_dependencies"]))
    actual, components = axiom_closures(nodes, adj)
    mismatches = []
    for name, axioms in actual.items():
        if set(axioms) - allowed:
            raise ValueError(f"Unapproved axiom dependency in {name}: {sorted(set(axioms)-allowed)}")
        cached = set(nodes[name]["lean_reported_axioms"])
        if not cached <= set(axioms):
            raise ValueError(f"Unexpected cached dependency absent from complete traversal: {name}")
        if cached != set(axioms):
            mismatches.append({"name": name, "cached": sorted(cached), "complete": axioms})
    return dict(status="passed", authority="Complete compiled type/value/recursor/constructor expression graph; SCC fixed point",
                allowed_axioms=sorted(allowed), declarations=len(nodes), project_declarations=len(inventory),
                project_modules=len(project_modules), strongly_connected_components=len(components),
                inventories={k: {n: actual[n] for n in sorted(expected[k])} for k in ("project", "imported", "reviewed")},
                cached_discrepancies=sorted(mismatches, key=lambda r: r["name"]),
                omissions_or_exemptions=[], cached_reports_authoritative=False)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lake", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    a = p.parse_args()
    os.chdir(ROOT)
    out = a.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    summary = json.loads((ROOT / "evidence/build-summary.json").read_text())
    reviewed = summary["compiled_reviewed_modules"]
    for item in reviewed:
        if sha(ROOT / item["source"]) != item["source_sha256"] or sha(ROOT / item["olean"]) != item["olean_sha256"]:
            raise ValueError(f"Reviewed compiled input drift: {item['source']}")
    expected = json.loads((ROOT / "scripts/axiom-registry.json").read_text())
    module_paths = {".".join(f.relative_to(ROOT / "formal").with_suffix("").parts):
                    ROOT / ".lake/build/lib/lean" / f.relative_to(ROOT / "formal").with_suffix(".olean")
                    for f in sorted((ROOT / "formal").rglob("*.lean"))}
    modules = ["CVQKD"] + [r["module"] for r in reviewed]
    roots = sorted(set().union(*(set(v) for v in expected.values())))
    for filename, values in [("modules.txt", modules), ("project-modules.txt", sorted(module_paths)), ("roots.txt", roots)]:
        (out / filename).write_text("\n".join(values) + "\n")
    env = os.environ.copy()
    env["PATH"] = str(a.lake.parent) + os.pathsep + env.get("PATH", "")
    lake_path = subprocess.check_output([str(a.lake), "env", "printenv", "LEAN_PATH"], text=True, env=env).strip()
    env["LEAN_PATH"] = str(ROOT / "tmp/cache-independent-reviewed") + os.pathsep + lake_path
    lean = str(a.lake.parent / "lean")
    # The Lean shell's default pool ignores LEAN_NUM_THREADS. This nested
    # compiler runs alone; pin its pool explicitly like the direct probes.
    cmd = [lean, "-j1", "--run", str(ROOT / "tools/proof-explorer/AxiomAudit.lean"), "--graph",
           str(out / "modules.txt"), str(out / "project-modules.txt"), str(out / "roots.txt"), str(out / "expressions.jsonl")]
    start = time.monotonic()
    with (out / "extraction.log").open("w") as log:
        log.write("Command: " + json.dumps(cmd) + "\n")
        log.flush()
        child = subprocess.Popen(cmd, env=env, stdout=log, stderr=subprocess.STDOUT)
        while child.poll() is None:
            try:
                child.wait(timeout=20)
            except subprocess.TimeoutExpired:
                print(f"Cache-independent extraction: {time.monotonic()-start:.0f}s elapsed; partial log retained", flush=True)
    if child.returncode:
        raise ValueError(f"Complete extraction failed ({child.returncode}): {(out/'extraction.log').read_text()[-5000:]}")
    report = validate(list(read_rows(out / "expressions.jsonl")), expected, module_paths)
    report.update(source_revision=summary["source_revision"], source_sha256=summary["source_sha256"],
                  extraction_command=cmd, extraction_exit_code=child.returncode,
                  elapsed_seconds=round(time.monotonic()-start, 3),
                  reviewed_compiled_sources=reviewed,
                  input_sha256={f.name: sha(f) for f in out.iterdir() if f.is_file()})
    write_gzip(out / "expressions.jsonl.gz", (out / "expressions.jsonl").read_bytes())
    (out / "report.json").write_bytes(json_bytes(report))
    print(f"Authoritative axiom policy passed: {report['project_declarations']} project declarations; "
          f"{report['declarations']} complete closures; {len(report['cached_discrepancies'])} recomputed cached discrepancies", flush=True)


if __name__ == "__main__":
    main()

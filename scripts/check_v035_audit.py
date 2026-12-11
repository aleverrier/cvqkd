#!/usr/bin/env python3
"""Audit one freshly rebuilt project closure, with resumable exact evidence.

The passed check_v035.py receipt is the only project-object authority and its
LEAN_PATH is used without additions. Ordinary #print axioms are recorded but
the established complete-expression/SCC validator decides axiom policy.
Pinned official LeanChecker runs natively by default, with an optional source
interpreter mode and an explicit bounded worker count. It replays exactly the
fresh project modules. Other Lean probes use -j1.
Pinned third-party objects are imported, not rebuilt/replayed.
No historical registry or evidence is modified. This is verification tooling,
outside the certified mathematical library.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_cache_independent_axioms import ALLOWED, validate
from graph import read_rows, write_gzip
from toolchain_utils import resolve_toolchain

PROBES = ("V035Inventory.lean", "V035AllAxioms.lean", "V035Types.lean", "V035SafetyAudit.lean")


def sha(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def stable(value) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def same_path(left: Path, right: Path) -> bool:
    """Permit physically identical macOS spellings, never textual case folding."""
    if left.resolve() == right.resolve():
        return True
    return left.exists() and right.exists() and left.samefile(right)


def inside_roots(path, roots):
    if any(path.is_relative_to(root) for root in roots):
        return True
    return any(same_path(parent, root) for parent in path.parents for root in roots)


def atomic_json(path: Path, data):
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    temporary.replace(path)


def artifact_manifest(roots, label, deadline):
    """Hash every compiled facet in the explicit pinned dependency roots."""
    paths = sorted({path.resolve() for root in roots for path in root.rglob("*.olean*")
                    if path.is_file() and (path.name.endswith(".olean") or ".olean." in path.name)})
    result = {}
    began = time.monotonic()
    for i, path in enumerate(paths):
        require(time.monotonic() < deadline, f"Audit time budget exhausted while {label}")
        result[str(path)] = sha(path)
        if i % 250 == 0 or i + 1 == len(paths):
            print(f"AUTHENTICATE {label}: {i + 1}/{len(paths)} facets; {time.monotonic()-began:.0f}s", flush=True)
    return result


def closure(target, sources):
    order, graph, active, done = [], {}, set(), set()

    def visit(module):
        require(module in sources, f"No project source: {module}")
        if module in done:
            return
        require(module not in active, f"Import cycle: {module}")
        active.add(module)
        graph[module] = re.findall(r"^import\s+(CVQKD[\w.]*)", sources[module].read_text(), re.M)
        for dependency in graph[module]:
            visit(dependency)
        active.remove(module)
        done.add(module)
        order.append(module)

    visit(target)
    return order, graph


def parse_inventory(text):
    require(text.count("V035_INVENTORY_COMPLETE") == 1, "Incomplete actual inventory")
    modules, declarations = {}, {}
    for name, path, private in re.findall(r"^V035_MODULE\t([^\t]+)\t([^\t]+)\t(true|false)$", text, re.M):
        require(name not in modules, f"Duplicate loaded module: {name}")
        modules[name] = {"olean_path": path, "private_loaded": private == "true"}
    pattern = r"^V035_DECL\t([^\t]+)\t([^\t]+)\t([^\t]+)\t(true|false)\t(true|false)\t(true|false)$"
    for module, name, kind, public, unsafe, partial in re.findall(pattern, text, re.M):
        require(name not in declarations, f"Duplicate project declaration: {name}")
        declarations[name] = dict(module=module, kind=kind, public=public == "true",
                                  unsafe=unsafe == "true", partial=partial == "true")
    require(modules and declarations, "Empty actual inventory")
    return modules, declarations


def parse_axioms(text, names):
    rows = re.findall(r"^'(.*)' depends on axioms:\s*\[([^]]*)\]", text, re.M)
    rows += [(n, "") for n in re.findall(r"^'(.*)' does not depend on any axioms", text, re.M)]
    require(Counter(n for n, _ in rows) == Counter(names), "Actual #print axioms coverage differs")
    footer = re.findall(r"^V035_AXIOMS_COMPLETE\t(\d+)$", text, re.M)
    require(footer == [str(len(names))], "Incomplete actual #print axioms footer")
    return {n: sorted(a.strip() for a in axioms.split(",") if a.strip()) for n, axioms in rows}


def check_types(text, names):
    begins = re.findall(r"^V035_TYPE_BEGIN\t([^\r\n]+)$", text, re.M)
    ends = re.findall(r"^V035_TYPE_END\t([^\r\n]+)$", text, re.M)
    require(Counter(begins) == Counter(names) == Counter(ends), "Complete type coverage differs")
    require(re.findall(r"^V035_TYPES_COMPLETE\t(\d+)$", text, re.M) == [str(len(names))],
            "Incomplete complete-types footer")
    for name in names:
        body = text.split("V035_TYPE_BEGIN\t" + name + "\n", 1)[1].split("V035_TYPE_END\t" + name + "\n", 1)[0]
        require(body.strip() and "⋯" not in body and "…" not in body,
                f"Omitted/truncated printed type: {name}")


class Campaign:
    def __init__(self, out, env, inputs, resume, budget, timeout, began):
        self.out, self.env, self.inputs = out, env, inputs
        self.start, self.budget, self.timeout = began, budget, timeout
        self.receipt = out / "audit.json"
        out.mkdir(parents=True, exist_ok=resume)
        if resume:
            self.data = json.loads(self.receipt.read_text())
            require(self.data["input_fingerprint"] == stable(inputs), "Audit input drift on resume; use new output directory")
        else:
            self.data = dict(started_utc=datetime.now(timezone.utc).isoformat(),
                             input_fingerprint=stable(inputs), inputs=inputs, steps=[], completed={})
        self.data.update(status="running", worker_limit=inputs["kernel_threads"],
                         probe_worker_limit=1, kernel_worker_limit=inputs["kernel_threads"],
                         kernel_runtime=inputs["kernel_runtime"],
                         simultaneous_subprocesses=1,
                         dependency_source_rebuild=False, third_party_kernel_replay=False,
                         independent_kernel_reimplementation_run=False,
                         cached_axiom_reports_authoritative=False)
        self.save()

    def save(self):
        self.data["last_elapsed_seconds"] = time.monotonic() - self.start
        atomic_json(self.receipt, self.data)

    def run(self, label, command, outputs=(), extra_env=None, cache=True, input_files=()):
        command = [str(x) for x in command]
        input_hashes = {str(path): sha(Path(path)) for path in input_files}
        signature = stable({"command": command, "inputs": self.inputs, "env": extra_env or {},
                            "input_files_sha256": input_hashes})
        prior = self.data["completed"].get(label)
        if cache and prior and prior["signature"] == signature and all(
                (self.out / p).is_file() and sha(self.out / p) == h for p, h in prior["files"].items()):
            print(f"RESUME {label}: verified checkpoint", flush=True)
            return (self.out / prior["log"]).read_text()
        require(time.monotonic() - self.start < self.budget, "Audit time budget exhausted")
        log = self.out / f"{len(self.data['steps']):03d}-{label}.log"
        step = dict(label=label, command=command, status="running", log=log.name,
                    input_files_sha256=input_hashes,
                    environment={k: self.env[k] for k in ("LEAN_PATH", "LEAN_NUM_THREADS", "PATH")},
                    extra_environment=extra_env or {}, started_utc=datetime.now(timezone.utc).isoformat())
        self.data["steps"].append(step)
        self.save()
        print(f"AUDIT {label}", flush=True)
        began = time.monotonic()
        timed_out = False
        process = None
        try:
            with log.open("w") as handle:
                process = subprocess.Popen(command, cwd=ROOT, env={**self.env, **(extra_env or {})},
                                           stdout=handle, stderr=subprocess.STDOUT, start_new_session=True)
                while process.poll() is None:
                    remaining = min(self.timeout - (time.monotonic() - began),
                                    self.budget - (time.monotonic() - self.start))
                    if remaining <= 0:
                        timed_out = True
                        break
                    try:
                        process.wait(timeout=min(20, remaining))
                    except subprocess.TimeoutExpired:
                        print(f"  {label}: {time.monotonic()-began:.0f}s; partial log/checkpoint saved", flush=True)
                        self.save()
        finally:
            if process is not None and process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
            step.update(exit_status=process.returncode if process is not None else None,
                        elapsed_seconds=time.monotonic()-began, timed_out=timed_out,
                        log_sha256=sha(log) if log.exists() else None,
                        status="passed" if process is not None and process.returncode == 0 and not timed_out else "failed")
            self.save()
        require(step["status"] == "passed", f"{label} failed; see {log}")
        require(input_hashes == {path: sha(Path(path)) for path in input_hashes},
                f"Generated stage inputs changed during {label}")
        files = {log.name: sha(log)}
        for output in outputs:
            path = Path(output)
            require(path.is_file(), f"Missing stage output: {path}")
            files[str(path.relative_to(self.out))] = sha(path)
        self.data["completed"][label] = dict(signature=signature, log=log.name, files=files)
        self.save()
        return log.read_text()


def main():
    began = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-build", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--target", default="CVQKD.V035")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--max-seconds", type=int, default=1800)
    parser.add_argument("--step-timeout", type=int, default=1800)
    parser.add_argument("--kernel-threads", type=int, choices=(1, 2, 4), default=1,
                        help="Workers for official kernel replay only; all source/probe steps remain single-worker")
    parser.add_argument("--kernel-runtime", choices=("native", "interpreted"), default="native",
                        help="Pinned official checker executable, or its pinned source through lean --run")
    parser.add_argument("--validate-only", action="store_true", help="Only authenticate source receipt/pins; never mark proof audit passed")
    args = parser.parse_args()
    def interrupted(signum, _frame):
        raise KeyboardInterrupt(f"Interrupted by signal {signum}; subprocess and partial evidence preserved")
    signal.signal(signal.SIGTERM, interrupted)
    require(args.max_seconds > 0 and args.step_timeout > 0, "Timeouts must be positive")
    require(re.fullmatch(r"CVQKD(?:\.[A-Za-z0-9_]+)*", args.target), "Invalid project target")
    source_receipt = args.source_build.resolve()
    source = json.loads(source_receipt.read_text())
    require(source.get("status") == "passed", "Source replay must be complete and passed before auditing")
    require(source.get("inherited_project_objects_used") is False, "Receipt permits inherited project objects")
    require(source.get("threads") == 1, "Source receipt worker policy differs")
    sources = {".".join(p.relative_to(ROOT / "formal").with_suffix("").parts): p
               for p in (ROOT / "formal").rglob("*.lean")}
    order, graph = closure(args.target, sources)
    require(len(source["modules"]) == len(set(source["modules"])) and set(order) == set(source["modules"]),
            "Receipt module set is not exactly the target's project source closure; resume source replay with --target")
    obj = (source_receipt.parent / "objects").resolve()
    require(source["lean_path"] and same_path(Path(source["lean_path"][0]), obj), "Unexpected fresh project object root")
    lean_path = [Path(p).resolve() for p in source["lean_path"]]
    require(len(lean_path) == len(set(lean_path)), "Duplicated LEAN_PATH entry")
    actual_objects = {".".join(p.relative_to(obj).with_suffix("").parts): p for p in obj.rglob("*.olean")}
    require(set(actual_objects) == set(order), "Fresh object tree contains missing or extra project modules")
    require(not list(obj.rglob("*.olean.*")), "Project sidecar facets are not authenticated by this source receipt")
    for entry in lean_path[1:]:
        require(not (entry / "CVQKD").exists() and not (entry / "CVQKD.olean").exists(),
                f"Inherited project objects in LEAN_PATH: {entry}")
    toolchain = resolve_toolchain(ROOT)
    lean = (toolchain / "bin" / "lean").resolve()
    checker = toolchain / "src/lean/LeanChecker.lean"
    if args.kernel_runtime == "interpreted":
        require(checker.is_file(), f"Interpreted kernel mode requires {checker}")
    dependency_roots = {(Path(dep["path"]) / ".lake/build/lib/lean").resolve()
                        for dep in source["dependencies"].values()}
    dependency_roots.add((toolchain / "lib/lean").resolve())
    allowed_roots = {obj} | dependency_roots
    normalized_path = []
    for entry in lean_path:
        matches = [root for root in allowed_roots if same_path(entry, root)]
        require(len(matches) == 1, f"Unpinned or ambiguous LEAN_PATH root: {entry}")
        normalized_path.append(matches[0])
    require(len(normalized_path) == len(set(normalized_path)) and set(normalized_path) == allowed_roots,
            "LEAN_PATH must contain exactly fresh project objects and pinned dependency/toolchain roots")
    lean_path = normalized_path
    require(sha(lean) == source["lean_sha256"], "Compiler hash differs from source replay")
    require(source.get("source_driver_sha256") == sha(ROOT / "scripts/check_v035.py"),
            "Source driver differs from the source-time receipt")
    require(source.get("dependency_artifacts_sha256") == stable(source.get("dependency_artifacts")),
            "Missing or inconsistent source-time dependency artifact fingerprint")
    dependency_artifacts = artifact_manifest(dependency_roots, "source-time dependency artifacts", began + args.max_seconds)
    require(dependency_artifacts == source["dependency_artifacts"],
            "Pinned dependency artifact bytes differ from the source-time snapshot")
    require(source["pins"] == {p: sha(ROOT / p) for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")},
            "Pinned project inputs drifted")
    authenticated = {}
    for module in order:
        item, output = source["completed"][module], actual_objects[module]
        require(not output.is_symlink(), f"Fresh module object is a symlink: {module}")
        expected_inputs = dict(source_sha256=sha(sources[module]), dependency_objects={d: sha(actual_objects[d]) for d in graph[module]})
        require(item["inputs"] == expected_inputs and item["object_sha256"] == sha(output), f"Source/object/dependency drift: {module}")
        step = source["steps"][item["step"]]
        require(step["module"] == module and step["exit_status"] == 0 and not step.get("timed_out"), f"No passed source step: {module}")
        require(sha(source_receipt.parent / step["log"]) == step["log_sha256"], f"Source log drift: {module}")
        command = step["command"]
        require(Path(command[0]).resolve() == lean and all(flag in command for flag in
                ("-j1", "-DautoImplicit=false", "-DwarningAsError=true")), f"Source-check command policy differs: {module}")
        require(Path(command[-1]).resolve() == sources[module].resolve() and
                Path(command[command.index("-o") + 1]).resolve() == output.resolve(), f"Source step path mismatch: {module}")
        authenticated[module] = dict(source=str(sources[module].relative_to(ROOT)), inputs=expected_inputs,
                                     olean_path=str(output), object_sha256=sha(output), source_log_sha256=step["log_sha256"])
    tools = [Path(__file__).resolve(), ROOT / "scripts/check_v035.py", ROOT / "scripts/toolchain_utils.py",
             *(ROOT / "scripts" / p for p in PROBES),
             ROOT / "scripts/check_cache_independent_axioms.py", ROOT / "tools/proof-explorer/graph.py",
             ROOT / "tools/proof-explorer/AxiomAudit.lean", lean.parent / "leanchecker"]
    if checker.is_file():
        tools.append(checker)
    inputs = dict(target=args.target, kernel_threads=args.kernel_threads, kernel_runtime=args.kernel_runtime,
                  source_receipt=str(source_receipt), source_receipt_sha256=sha(source_receipt),
                  source_base_revision=source["base_revision"], lean_sha256=sha(lean), pins=source["pins"],
                  lean_path=source["lean_path"], modules=authenticated, dependencies=source["dependencies"],
                  dependency_artifacts_sha256=source["dependency_artifacts_sha256"],
                  tools_sha256={str(p): sha(p) for p in tools})
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(source["lean_path"]), LEAN_NUM_THREADS="1",
               PATH=str(lean.parent) + os.pathsep + os.environ.get("PATH", ""))
    campaign = Campaign(args.output.resolve(), env, inputs, args.resume, args.max_seconds, args.step_timeout, began)
    out = campaign.out
    try:
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        pinned = {p["name"].replace("«", "").replace("»", ""): p["rev"] for p in manifest["packages"]}
        require(set(pinned) == set(source["dependencies"]), "Dependency package inventory drift")
        for name, revision in pinned.items():
            dep = source["dependencies"][name]
            require(dep["revision"] == revision and dep["tracked_clean"] is True, f"Unpinned/dirty dependency receipt: {name}")
            path = Path(dep["path"]).resolve()
            actual = campaign.run("pin-" + name, ["git", "-C", path, "rev-parse", "HEAD"], cache=False).strip()
            dirty = campaign.run("clean-" + name, ["git", "-C", path, "status", "--porcelain", "--untracked-files=no"], cache=False).strip()
            require(actual == revision and not dirty, f"Pinned dependency checkout drift: {name}")
        if args.validate_only:
            campaign.data["status"] = "receipt_validated_only"
            return 0
        generated = out / "probes"
        generated.mkdir(exist_ok=True)
        for filename in PROBES:
            text = (ROOT / "scripts" / filename).read_text()
            require(text.startswith("import CVQKD.V035\n"), f"Unexpected probe template: {filename}")
            (generated / filename).write_text(text.replace("import CVQKD.V035\n", f"import {args.target}\n", 1))
        generated_hashes = {str(generated / filename): sha(generated / filename) for filename in PROBES}
        command_base = [lean, "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]
        inventory_text = campaign.run("inventory", [*command_base, generated / "V035Inventory.lean"],
                                      input_files=[generated / "V035Inventory.lean"])
        modules, declarations = parse_inventory(inventory_text)
        cache_objects = {}
        for module, row in modules.items():
            path = Path(row["olean_path"]).resolve()
            require(inside_roots(path, lean_path),
                    f"Loaded module is outside the receipt's LEAN_PATH: {module}")
            for facet in (path, Path(str(path) + ".server"), Path(str(path) + ".private")):
                if facet.exists():
                    cache_objects[str(facet)] = sha(facet)
        artifact_file = out / "loaded-object-hashes.json"
        if artifact_file.exists():
            require(json.loads(artifact_file.read_text())["objects"] == cache_objects,
                    "Loaded object bytes drifted on resume; use a fresh audit directory")
        atomic_json(artifact_file, dict(objects=cache_objects,
            trust_boundary="Project objects match the source receipt. Imported package objects are hashed here, "
                           "with pinned tracked-clean source checkouts; no third-party source rebuild is asserted."))
        project_modules = {m: row for m, row in modules.items() if m == "CVQKD" or m.startswith("CVQKD.")}
        require(set(project_modules) == set(order), "Actual loaded project modules differ from source receipt")
        for module, item in project_modules.items():
            require(item["private_loaded"] and same_path(Path(item["olean_path"]), actual_objects[module]),
                    f"Incorrect compiled project origin/private facet: {module}")
        require({d["module"] for d in declarations.values()} <= set(order), "Unexpected project owner")
        names = sorted(declarations)
        atomic_json(out / "project-inventory.json", dict(modules=project_modules, declarations=declarations))
        registry = dict(project=names, imported=[], reviewed=[])
        atomic_json(out / "axiom-registry.json", registry)
        (out / "modules.txt").write_text(args.target + "\n")
        (out / "project-modules.txt").write_text("\n".join(sorted(order)) + "\n")
        (out / "roots.txt").write_text("\n".join(names) + "\n")
        diff = campaign.run("changed-sources", ["git", "diff", "--name-only", source["base_revision"], "--", "formal"], cache=False)
        untracked = campaign.run("untracked-sources", ["git", "ls-files", "--others", "--exclude-standard", "--", "formal"], cache=False)
        changed = {".".join(Path(p).relative_to("formal").with_suffix("").parts)
                   for p in (diff + "\n" + untracked).splitlines() if p.endswith(".lean")}
        selected = sorted(m for m in order if m in changed or m == "CVQKD.V035" or
                          m.startswith("CVQKD.V035.") or m.split(".")[-1].startswith("Normalized") or
                          m.endswith(".CompleteSemantics"))
        require(selected, "No new/changed modules selected for complete type reporting")
        type_names = sorted(n for n, d in declarations.items() if d["module"] in selected)
        require(type_names, "No new declaration types selected")
        type_modules = out / "type-modules.txt"
        type_modules.write_text("\n".join(selected) + "\n")
        atomic_json(out / "type-declarations.json", dict(modules=selected, declarations=type_names))
        safety = campaign.run("logical-closure-safety", [*command_base, generated / "V035SafetyAudit.lean"],
                              input_files=[generated / "V035SafetyAudit.lean"])
        safety_rows = re.findall(r"^PROJECT_SAFETY_PASSED\t(\d+)\t(\d+)\t(\d+)$", safety, re.M)
        require(len(safety_rows) == 1 and int(safety_rows[0][0]) + int(safety_rows[0][1]) == len(names),
                "Logical safety inventory coverage differs")
        printed = campaign.run("actual-print-axioms", [*command_base, generated / "V035AllAxioms.lean"],
                               input_files=[generated / "V035AllAxioms.lean"])
        cached = parse_axioms(printed, names)
        atomic_json(out / "ordinary-print-axioms.json", dict(authoritative=False, reports=cached))
        types = campaign.run("complete-new-types", [*command_base, generated / "V035Types.lean"],
                             extra_env={"CVQKD_V035_TYPE_MODULES": str(type_modules)},
                             input_files=[generated / "V035Types.lean", type_modules])
        check_types(types, type_names)
        expression_path = out / "expressions.jsonl"
        campaign.run("complete-expression-extraction", [lean, "-j1", "--run", ROOT / "tools/proof-explorer/AxiomAudit.lean",
                     "--graph", out / "modules.txt", out / "project-modules.txt", out / "roots.txt", expression_path],
                     outputs=[expression_path],
                     input_files=[out / filename for filename in ("modules.txt", "project-modules.txt", "roots.txt")])
        expression_rows = list(read_rows(expression_path))
        report = validate(expression_rows, registry, actual_objects)
        for row in expression_rows:
            if row["record"] == "module":
                require(str(Path(row["olean_path"]).resolve()) in cache_objects,
                        f"Expression graph imported an uninventoried module: {row['name']}")
        del expression_rows
        write_gzip(out / "expressions.jsonl.gz", expression_path.read_bytes())
        atomic_json(out / "authoritative-axioms.json", report)
        replay_command = ([lean.parent / "leanchecker", "--verbose", "CVQKD"]
                          if args.kernel_runtime == "native" else
                          [lean, f"-j{args.kernel_threads}", "--run", checker, "--verbose", "CVQKD"])
        replay_environment = {"LEAN_NUM_THREADS": str(args.kernel_threads)}
        replay = campaign.run("project-kernel-replay", replay_command, extra_env=replay_environment)
        replayed = re.findall(r"^replaying ([^\r\n]+)$", replay, re.M)
        require(Counter(replayed) == Counter(order), "Official kernel replay coverage differs from exact project closure")
        atomic_json(out / "module-coverage.json", dict(status="passed", source_modules=sorted(order),
                    loaded_project_modules=sorted(project_modules), replayed_project_modules=sorted(replayed),
                    authoritative_expression_project_modules=sorted(order),
                    authoritative_expression_project_module_count=report["project_modules"]))
        # Recheck actual bytes at the end, not only the receipt's stored values.
        require(sha(source_receipt) == inputs["source_receipt_sha256"], "Source receipt changed during audit")
        for module, item in authenticated.items():
            require(sha(sources[module]) == item["inputs"]["source_sha256"] and
                    sha(actual_objects[module]) == item["object_sha256"], f"Project input changed during audit: {module}")
        for path, digest in inputs["tools_sha256"].items():
            require(sha(Path(path)) == digest, f"Audit tool changed during execution: {path}")
        for path, digest in generated_hashes.items():
            require(sha(Path(path)) == digest, f"Generated probe changed during execution: {path}")
        for path, digest in cache_objects.items():
            require(sha(Path(path)) == digest, f"Loaded object changed during audit: {path}")
        require(artifact_manifest(dependency_roots, "final dependency artifacts", began + args.max_seconds) ==
                dependency_artifacts, "Pinned dependency artifact inventory changed during audit")
        require(inputs["pins"] == {p: sha(ROOT / p) for p in inputs["pins"]}, "Pins changed during audit")
        for name, revision in pinned.items():
            path = Path(source["dependencies"][name]["path"]).resolve()
            actual = campaign.run("final-pin-" + name, ["git", "-C", path, "rev-parse", "HEAD"], cache=False).strip()
            dirty = campaign.run("final-clean-" + name, ["git", "-C", path, "status", "--porcelain", "--untracked-files=no"], cache=False).strip()
            require(actual == revision and not dirty, f"Pinned dependency changed during audit: {name}")
        campaign.data.update(status="passed", finished_utc=datetime.now(timezone.utc).isoformat(),
            project_modules=len(order), project_declarations=len(names), complete_type_declarations=type_names,
            logical_safety=dict(zip(("safe_project_roots", "compiler_runtime_helpers", "visited_logical_declarations"),
                                   map(int, safety_rows[0]))),
            allowed_axioms=sorted(ALLOWED), axiom_authority=report["authority"],
            authoritative_axiom_report="authoritative-axioms.json", cached_discrepancies=len(report["cached_discrepancies"]),
            kernel_replay=dict(implementation=("Pinned official LeanChecker native executable"
                                              if args.kernel_runtime == "native" else
                                              f"Pinned official LeanChecker source through lean -j{args.kernel_threads} --run"),
                              runtime=args.kernel_runtime,
                              threads=args.kernel_threads, command=[str(x) for x in replay_command],
                              environment=replay_environment,
                              source_sha256=sha(checker) if checker.is_file() else None,
                              binary_sha256=sha(lean.parent / "leanchecker"),
                              project_module_coverage="exact", fresh_all_dependencies=False),
            output_sha256={str(p.relative_to(out)): sha(p) for p in out.rglob("*")
                           if p.is_file() and p != campaign.receipt and not p.name.endswith(".tmp")})
        print(f"PASSED {len(order)} project modules; {len(names)} complete project declaration closures; "
              f"{len(type_names)} full new/changed declaration types", flush=True)
        return 0
    except BaseException as error:
        campaign.data.update(status="failed_or_interrupted", failure=str(error))
        raise
    finally:
        campaign.save()


if __name__ == "__main__":
    raise SystemExit(main())

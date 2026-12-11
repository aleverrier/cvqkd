"""Deterministic processing of expression exports. No Lean source parsing.

Expression edges point from a declaration to a prerequisite. Structural group
membership is tracked separately because registering an inductive family is
not a cyclic proof. Module imports never enter declaration reachability.
"""
from collections import deque
import gzip
import hashlib
import json
from pathlib import Path
import subprocess


PRINCIPAL_ROOTS = [
    "CVQKD.Integration.actualComponentCertificates",
    "CVQKD.VirtualSymmetry.arbitraryInputReduction",
    "CVQKD.Integration.ReconciliationProtocol.actual_protocol_secrecy",
    "CVQKD.Integration.ReconciliationProtocol.pm_cptp_native_protocol_joint_key_abort",
    "CVQKD.Benchmark.native_joint_key_abort_security_fixed_leakage",
]


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode()


def verified_tool_sources(repo, revision, paths):
    """A displayed tooling commit must contain the exact executed sources."""
    hashes = {}
    for relative in paths:
        current = (Path(repo) / relative).read_bytes()
        committed = subprocess.run(["git", "show", f"{revision}:{relative}"],
                                   cwd=repo, check=True, capture_output=True).stdout
        if current != committed:
            raise ValueError(f"Tool source differs from claimed revision {revision}: {relative}")
        hashes[relative] = hashlib.sha256(current).hexdigest()
    return hashes


def write_gzip(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("wb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as f:
            f.write(data)


def read_rows(path):
    opener = gzip.open if str(path).endswith(".gz") else open
    with opener(path, "rt") as f:
        yield from (json.loads(line) for line in f if line.strip())


def kernel_table_refs(dag):
    """Validate the shared expression table independently of direct edge export."""
    children = {"app": (1, 2), "lam": (3, 4), "forall": (3, 4),
                "let": (2, 3, 4), "metadata": (2,), "proj": (3,)}
    sizes = {"app": 3, "lam": 5, "forall": 5, "let": 6, "metadata": 3,
             "proj": 4, "const": 3, "sort": 2, "bvar": 2, "nat": 2, "string": 2}
    rows, refs = dag["nodes"], set()
    for i, row in enumerate(rows):
        if row[0] not in sizes or len(row) != sizes[row[0]]:
            raise ValueError(f"Unsupported or malformed kernel row: {row}")
        for position in children.get(row[0], ()):
            if not isinstance(row[position], int) or not 0 <= row[position] < i:
                raise ValueError(f"Invalid kernel child reference in row {i}: {row}")
        if row[0] in {"const", "proj"}:
            refs.add(row[1])
    seen, pending = set(), [dag["root"]]
    while pending:
        i = pending.pop()
        if not isinstance(i, int) or not 0 <= i < len(rows):
            raise ValueError(f"Invalid kernel root/child: {i}")
        if i not in seen:
            seen.add(i)
            pending.extend(rows[i][p] for p in children.get(rows[i][0], ()))
    if len(seen) != len(rows):
        raise ValueError("The kernel table contains unreachable subexpressions")
    return refs


def adjacency(nodes, structural=False):
    return {name: sorted(set(node["type_dependencies"] + node["value_dependencies"] +
                            (node["mutual_group"] + node["structural_members"]
                             if structural else [])) - {name})
            for name, node in nodes.items()}


def closure(adj, roots):
    seen = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in adj:
            raise ValueError(f"Missing declaration in closure: {name}")
        if name not in seen:
            seen.add(name)
            pending.extend(adj[name])
    return seen


def path_to(adj, source, target):
    """Shortest direct-expression path, preserving all intermediate nodes."""
    if source not in adj or target not in adj:
        return None
    previous = {source: None}
    queue = deque([source])
    while queue:
        n = queue.popleft()
        if n == target:
            path = []
            while n is not None:
                path.append(n)
                n = previous[n]
            return path[::-1]
        for d in adj[n]:
            if d not in previous:
                previous[d] = n
                queue.append(d)
    return None


def strongly_connected(adj):
    """Iterative Kosaraju; no recursion limit for large library closures."""
    reverse = {n: [] for n in adj}
    for n, ds in adj.items():
        for d in ds:
            if d not in reverse:
                raise ValueError(f"Missing declaration: {n} -> {d}")
            reverse[d].append(n)
    visited, order = set(), []
    for start in sorted(adj):
        if start in visited:
            continue
        stack = [(start, False)]
        while stack:
            n, done = stack.pop()
            if done:
                order.append(n)
            elif n not in visited:
                visited.add(n)
                stack.append((n, True))
                stack.extend((d, False) for d in reversed(adj[n]) if d not in visited)
    components, assigned = [], {}
    for start in reversed(order):
        if start in assigned:
            continue
        i = len(components)
        members, stack = [], [start]
        assigned[start] = i
        while stack:
            n = stack.pop()
            members.append(n)
            for d in reverse[n]:
                if d not in assigned:
                    assigned[d] = i
                    stack.append(d)
        components.append(sorted(members))
    return components, assigned


def axiom_closures(nodes, adj):
    components, assigned = strongly_connected(adj)
    dependencies = [set() for _ in components]
    users = [set() for _ in components]
    axioms = [set() for _ in components]
    for name, ds in adj.items():
        i = assigned[name]
        if nodes[name]["kind"] == "axiom":
            axioms[i].add(name)
        for d in ds:
            j = assigned[d]
            if i != j:
                dependencies[i].add(j)
                users[j].add(i)
    remaining = [len(d) for d in dependencies]
    queue = deque(i for i, k in enumerate(remaining) if not k)
    processed = 0
    while queue:
        i = queue.popleft()
        processed += 1
        for u in sorted(users[i]):
            axioms[u].update(axioms[i])
            remaining[u] -= 1
            if not remaining[u]:
                queue.append(u)
    assert processed == len(components)
    return {n: sorted(axioms[assigned[n]]) for n in nodes}, components


def package_roots(checkout, manifest):
    """Bind actual package directories to manifest entries by exact Git commit.

    Do not infer package origin from a namespace, or require the on-disk spelling
    to match the Lake package name (Physlib lives in `physlib` on this checkout).
    """
    directories = sorted(p.resolve() for p in (checkout / manifest["packagesDir"]).iterdir()
                         if p.is_dir() and (p / ".git").exists())
    revisions = {p: subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"],
                                            text=True).strip() for p in directories}
    result = {}
    for item in manifest["packages"]:
        matches = [p for p in directories if revisions[p] == item["rev"]]
        if len(matches) != 1:
            raise ValueError(f"Ambiguous or missing pinned directory for package {item['name']}: {matches}")
        result[item["name"]] = matches[0]
    return result


def module_provenance(module, checkout, manifest, revision, compiler_revision, package_directories):
    path = Path(module["olean_path"])
    if not path.is_absolute():
        path = checkout / path
    path = path.resolve()
    relative = Path(*module["name"].split(".")).with_suffix(".lean")
    package_root, package, url, rev = None, None, None, None
    for item in manifest["packages"]:
        name = item["name"].replace("«", "").replace("»", "")
        root = package_directories[item["name"]]
        if path.is_relative_to(root):
            package_root, package, url, rev = root, name, item["url"], item["rev"]
            break
    if package_root is None:
        build_root = (checkout / ".lake/build").resolve()
        if path.is_relative_to(build_root):
            package_root, package, url, rev = checkout, "cvqkd", "https://github.com/aleverrier/cvqkd", revision
            source = checkout / "formal" / relative
        else:
            roots = sorted(checkout.glob(".toolchains/lean-4.33.1-*"))
            matches = [r for r in roots if path.is_relative_to(r.resolve())]
            if len(matches) != 1:
                raise ValueError(f"Unresolved compiled package origin: {module['name']}: {path}")
            package_root, package, url, rev = matches[0], "lean", "https://github.com/leanprover/lean4", compiler_revision
            source = package_root / "src/lean" / relative
            if not source.exists() and (package_root / "src/lean/lake" / relative).exists():
                source = package_root / "src/lean/lake" / relative
    else:
        source = package_root / relative
        if not source.exists():
            # Some Lake packages use a src directory; origin is still the
            # compiled artifact, not a guess from the declaration namespace.
            options = [p for p in package_root.rglob(str(relative))
                       if ".lake" not in p.relative_to(package_root).parts]
            source = options[0] if len(options) == 1 else None
    source_path = source.relative_to(package_root).as_posix() if source and source.exists() else None
    if package == "lean" and source_path:
        source_path = source_path.replace("src/lean/", "src/", 1)
    url = url.removesuffix(".git")
    if url.startswith("git@github.com:"):
        url = "https://github.com/" + url.split(":", 1)[1]
    result = {k: v for k, v in module.items() if k not in {"record", "olean_path"}}
    result.update(package=package, revision=rev, repository=url,
                  source_path=source_path,
                  source_sha256=hashlib.sha256(source.read_bytes()).hexdigest() if source_path else None,
                  olean_path=path.relative_to(package_root).as_posix(),
                  olean_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                  project=package == "cvqkd")
    return result


def compare_authoritative_inventory(path, checkout, revision, nodes, axioms):
    """Join an explorer export to a fresh complete-project verification run.

    The old export-bound discrepancy receipts remain usable for reproducing the
    historical snapshot. New candidates instead require the normal checker's
    freshly computed, complete-expression policy, with no discrepancy whitelist.
    """
    import sys
    path = Path(path).resolve()
    report = json.loads(path.read_text())
    if (report.get("status") != "passed" or report.get("source_revision") != revision or
            report.get("omissions_or_exemptions") != [] or
            report.get("cached_reports_authoritative") is not False):
        raise ValueError("Axiom authority is not a successful complete check of this source")
    for relative, digest in report["source_sha256"].items():
        if hashlib.sha256((checkout / relative).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Authoritative checked source changed: {relative}")
    graph_path = path.parent / "expressions.jsonl.gz"
    raw = gzip.decompress(graph_path.read_bytes())
    if hashlib.sha256(raw).hexdigest() != report["input_sha256"]["expressions.jsonl"]:
        raise ValueError("Authoritative expression graph drift")
    rows = [json.loads(line) for line in raw.splitlines() if line]
    # Reuse the normal policy's coverage/provenance/fail-closed validation. The
    # source of this validator is itself hashed by the successful check above.
    sys.path.insert(0, str(checkout / "scripts"))
    from check_cache_independent_axioms import validate
    expected = json.loads((checkout / "scripts/axiom-registry.json").read_text())
    paths = {".".join(p.relative_to(checkout / "formal").with_suffix("").parts):
             checkout / ".lake/build/lib/lean" / p.relative_to(checkout / "formal").with_suffix(".olean")
             for p in sorted((checkout / "formal").rglob("*.lean"))}
    recomputed = validate(rows, expected, paths)
    for field in ["inventories", "cached_discrepancies", "project_modules", "project_declarations", "declarations"]:
        if recomputed[field] != report[field]:
            raise ValueError(f"Authoritative policy receipt mismatch: {field}")
    complete = {r["name"]: r for r in rows if r["record"] == "declaration"}
    complete_adj = {name: sorted(set(row["type_dependencies"] + row["value_dependencies"] +
                                    row["structural_dependencies"])) for name, row in complete.items()}
    complete_axioms, _ = axiom_closures(complete, complete_adj)
    for name, node in nodes.items():
        if name not in complete:
            raise ValueError(f"Explorer declaration absent from authoritative closure: {name}")
        other = complete[name]
        if (node["module"] != other["module"] or node["kind"] != other["kind"] or
                any(set(node[k]) != set(other[k]) for k in ["type_dependencies", "value_dependencies"]) or
                axioms[name] != complete_axioms[name]):
            raise ValueError(f"Explorer and authoritative compiled dependencies disagree: {name}")
    return dict(path=path.name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                source_revision=revision, project_declarations=report["project_declarations"],
                complete_declarations=report["declarations"], compared_explorer_declarations=len(nodes),
                fresh_cached_discrepancies=len(report["cached_discrepancies"]))


def normalize(raw_path, checkout, output, revision, axiom_review=None, *, axiom_authority=None,
              additional_endpoints=()):
    if axiom_review and axiom_authority:
        raise ValueError("Choose a historical discrepancy receipt or a fresh complete authority")
    checkout, output = Path(checkout).resolve(), Path(output)
    rows = list(read_rows(raw_path))
    if not rows or rows[-1].get("status") != "complete":
        raise ValueError("Export is incomplete; refusing to represent missing information as empty edges")
    failures = [r for r in rows if r["record"] == "failure"]
    if failures:
        raise ValueError(f"Extraction failed: {failures}")
    header = rows[0]
    if header["schema"] != 2:
        raise ValueError("Expected complete kernel tables from exporter schema 2")
    nodes = {r["name"]: r for r in rows if r["record"] == "declaration"}
    assert len(nodes) == rows[-1]["declarations"]
    manifest = json.loads((checkout / "lake-manifest.json").read_text())
    compiler_revision = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    package_directories = package_roots(checkout, manifest)
    modules = {r["name"]: module_provenance(r, checkout, manifest, revision, compiler_revision, package_directories)
               for r in rows if r["record"] == "module"}
    expression = adjacency(nodes)
    support = adjacency(nodes, structural=True)
    axioms, groups = axiom_closures(nodes, support)
    forbidden = sorted({a for values in axioms.values() for a in values} -
                       {"Classical.choice", "Quot.sound", "propext"})
    if forbidden:
        raise ValueError(f"Unapproved axioms in the expression closure: {forbidden}")
    mismatches = []
    for name, n in nodes.items():
        if kernel_table_refs(n["kernel_type"]) != set(n["type_dependencies"]):
            raise ValueError(f"Kernel type table/direct expression references disagree: {name}")
        if n["kernel_body"] and kernel_table_refs(n["kernel_body"]) != set(n["value_dependencies"]):
            raise ValueError(f"Kernel body table/direct expression references disagree: {name}")
        m = modules[n["module"]]
        n.pop("record")
        n.update(package=m["package"], project=m["project"], source_path=m["source_path"],
                 source_revision=m["revision"], source_sha256=m["source_sha256"],
                 source_url=f"{m['repository']}/blob/{m['revision']}/{m['source_path']}" if m["source_path"] else None,
                 actual_transitive_axioms=axioms[name], root_membership=[], expression_root_membership=[])
        if n["source_url"] and n["range"]:
            n["source_url"] += f"#L{n['range']['line']}-L{n['range']['end_line']}"
        if sorted(n["lean_reported_axioms"]) != axioms[name]:
            mismatches.append({"name": name, "reported": n["lean_reported_axioms"], "computed": axioms[name]})
        n["axiom_cache_status"] = "underreported" if sorted(n["lean_reported_axioms"]) != axioms[name] else "matches"
    review_status = "all_match"
    if mismatches and axiom_review:
        review = json.loads(Path(axiom_review).read_text())
        raw_hash = hashlib.sha256(Path(raw_path).read_bytes()).hexdigest()
        if (review.get("status") != "confirmed_pinned_cache_underreport" or
            review.get("source_revision") != revision or
            review.get("raw_export_sha256") != raw_hash or
            review.get("exact_mismatches") != sorted(mismatches, key=lambda x: x["name"])):
            raise ValueError("The reviewed axiom discrepancy does not match this exact export")
        review_status = "confirmed_pinned_cache_underreport"
    authority = None
    if axiom_authority:
        authority = compare_authoritative_inventory(axiom_authority, checkout, revision, nodes, axioms)
        review_status = "fresh_cache_independent_authority"
    roots = list(dict.fromkeys([*PRINCIPAL_ROOTS, *additional_endpoints]))
    endpoints = {}
    for root in roots:
        if root not in nodes:
            raise ValueError(f"Principal endpoint was not exported: {root}")
        expr, supp = closure(expression, [root]), closure(support, [root])
        project = {n for n in supp if nodes[n]["project"]}
        expr_project = {n for n in expr if nodes[n]["project"]}
        def imported_boundary(project_set):
            boundary = []
            for n in sorted(project_set):
                for field in ["type_dependencies", "value_dependencies"]:
                    boundary.extend({"from": n, "to": d, "kind": field.removesuffix("_dependencies")}
                                    for d in nodes[n][field] if not nodes[d]["project"])
            return boundary
        boundary = imported_boundary(expr_project)
        support_boundary = imported_boundary(project)
        for n in supp:
            nodes[n]["root_membership"].append(root)
        for n in expr:
            nodes[n]["expression_root_membership"].append(root)
        endpoints[root] = dict(expression_closure=sorted(expr),
                               project_expression_closure=sorted(expr_project),
                               project_kernel_support_closure=sorted(project),
                               kernel_support_closure=sorted(supp), imported_boundary=boundary,
                               kernel_support_imported_expression_boundary=support_boundary,
                               axioms=axioms[root], binders=nodes[root]["binders"],
                               counts=dict(expression=len(expr), project_expression=len(expr_project),
                                           kernel_support=len(supp), project_kernel_support=len(project),
                                           imported_boundary_nodes=len({x['to'] for x in boundary}),
                                           kernel_support_imported_boundary_nodes=len({x['to'] for x in support_boundary})))
    metadata = dict(schema=header["schema"], source_revision=revision,
                    raw_export_sha256=hashlib.sha256(Path(raw_path).read_bytes()).hexdigest(),
                    normalizer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    preserved_proof_revision="cedf0f54b8915b7cfaa03b6b91b3e2b50fff9dff",
                    compiler_revision=compiler_revision, dependency_manifest=manifest,
                    roots=roots, extraction_seeds=header["roots"],
                    orientation="A -> B means A uses B",
                    body_loading=header["loading"],
                    type_representation="Every type has a complete shared kernel-expression table. Display strings show all binders/conclusions and suppress implicit call arguments; the tables preserve them. Seed bodies have the same exact kernel structure, with metadata annotations represented diagnostically.",
                    kernel_table_validation="All child indices, reachability and serialized type/seed-body references match the separate direct-expression traversal",
                    nodes=len(nodes), modules=len(modules),
                    project_nodes=sum(n["project"] for n in nodes.values()),
                    axioms=sorted(n for n in nodes if nodes[n]["kind"] == "axiom"),
                    axiom_mismatches=mismatches,
                    axiom_comparison_status=review_status if axiom_review or axiom_authority or not mismatches else "unreviewed_discrepancy",
                    axiom_review_sha256=hashlib.sha256(Path(axiom_review).read_bytes()).hexdigest() if axiom_review else None,
                    cache_independent_authority=authority,
                    structural_cycles=[g for g in groups if len(g) > 1],
                    closure_note="Kernel support additionally registers mutual groups and constructors; membership is not a proof-expression edge.",
                    extraction_status="complete")
    output.mkdir(parents=True, exist_ok=True)
    dataset = b"".join(json_bytes(nodes[n]) for n in sorted(nodes))
    write_gzip(output / "declarations.jsonl.gz", dataset)
    write_gzip(output / "endpoints.json.gz", json_bytes(endpoints))
    (output / "modules.json").write_bytes(json_bytes([modules[n] for n in sorted(modules)]))
    (output / "metadata.json").write_bytes(json_bytes(metadata))
    if mismatches and not axiom_review and not axiom_authority:
        raise ValueError(f"Axiom closure disagrees with Lean on {len(mismatches)} declarations; see metadata")
    return metadata, endpoints


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raw", required=True)
    p.add_argument("--checkout", required=True)
    p.add_argument("--output", required=True)
    p.add_argument("--revision", required=True)
    p.add_argument("--axiom-review", help="Exact export-bound receipt for a reproduced cache discrepancy; never suppresses unapproved axioms")
    p.add_argument("--axiom-authority", help="Fresh strengthened check's report.json, with its complete compressed expression graph")
    p.add_argument("--endpoint", action="append", default=[], help="Additional principal endpoint; repeat as needed")
    a = p.parse_args()
    metadata, endpoints = normalize(a.raw, a.checkout, a.output, a.revision, a.axiom_review,
                                    axiom_authority=a.axiom_authority, additional_endpoints=a.endpoint)
    print(json.dumps({"nodes": metadata["nodes"], "modules": metadata["modules"],
                      "project_nodes": metadata["project_nodes"],
                      "endpoints": {n: r["counts"] for n, r in endpoints.items()}}, indent=2))

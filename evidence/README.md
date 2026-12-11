# Compact verification evidence

This directory retains lightweight, path-sanitised verification artifacts from the checked formalisation snapshot `d631a86be4cb49d044f788b438cf7a977be824d8`:

- [`source-hashes.json`](source-hashes.json): SHA-256 hashes of all 523 `.lean` source files in `formal/` plus `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`, verifying exact byte identity with `d631a86b`.
- [`FINAL.json`](FINAL.json): Summary receipt of the 448-module fresh warning-strict source build, complete 89,975-declaration expression-graph axiom audit, and official native `leanchecker` kernel replay.
- [`actual-print-axioms.log`](actual-print-axioms.log): Complete `#print axioms` output for all 8,741 project-owned declarations in the `CVQKD.V035` endpoint closure (only `propext`, `Classical.choice`, and `Quot.sound` occur).

Multi-hundred-megabyte raw expression graphs and per-module build logs are omitted to keep this release repository compact; they can be regenerated locally via [`REPRODUCE.md`](../REPRODUCE.md).

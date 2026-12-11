# Reproduction guide

This repository pins Lean and all Lean dependencies to immutable revisions:

- **Lean toolchain:** `leanprover/lean4:v4.33.1` ([`lean-toolchain`](lean-toolchain))
- **Mathlib:** `0df444a360eaa60ab8c11dca51a86af692955474` ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json))
- **Physlib:** `6a09b2d1761a0d4430083045a247eb121d8da260` ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json))

Do **not** run `lake update` when reproducing the checked proof.

---

## 1. Quick Lean build and endpoint check

Install [elan](https://github.com/leanprover/elan) so that `lake` and `lean` automatically use `leanprover/lean4:v4.33.1`. From the repository root:

```sh
# Fetch pinned third-party compiled caches (Mathlib/Physlib)
lake exe cache get

# Build the finite-key security closure (448 frozen modules + CVQKD.Main alias)
lake build CVQKD.Main CVQKD.V035

# Verify principal endpoint types and print actual axioms
lake env lean -DautoImplicit=false scripts/verify_endpoints.lean

# Replay the main endpoint modules in the official Lean kernel checker
lake env leanchecker CVQKD.Main
```

To build the entire certified library (all 523 modules, including the concrete `22,123,320`-bit finite application in `CVQKD.Batched.Application`):

```sh
lake build CVQKD
```

### Expected axiom output

`scripts/verify_endpoints.lean` prints `#print axioms` for the principal endpoints. Every endpoint depends **only** on:

```text
[propext, Classical.choice, Quot.sound]
```

A clean build imports pinned third-party `.olean` files; it is not a from-source rebuild of Mathlib, Physlib, or the Lean compiler.

---

## 2. Full warning-strict rebuild, expression-graph axiom audit, and kernel replay

For a complete, resumable fresh-object rebuild of all 448 endpoint modules (`-j1 -DautoImplicit=false -DwarningAsError=true`), followed by inventory coverage, logical safety closure, actual `#print axioms`, complete type printing, cache-independent expression-graph SCC axiom validation, and native `leanchecker` replay across all 448 modules:

```sh
# Step 1: Prepare pinned dependencies once (fetches Mathlib cache and builds the
# imported Physlib/QuantumInfo modules; check_v035.py ignores CVQKD's own oleans)
lake exe cache get
lake build QuantumInfo.Channels.Unbundled QuantumInfo.ForMathlib.HermitianMat.CFC \
  QuantumInfo.ForMathlib.HermitianMat.Proj QuantumInfo.ForMathlib.HermitianMat.Schatten \
  QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

# Step 2: Fresh warning-strict compilation into an isolated output directory
python3 scripts/check_v035.py \
  --target CVQKD.V035 \
  --output /tmp/cvqkd-recheck \
  --max-seconds 7200

# Step 3: Full proof audit and native Lean kernel replay
python3 scripts/check_v035_audit.py \
  --source-build /tmp/cvqkd-recheck/source-build.json \
  --output /tmp/cvqkd-recheck-audit \
  --target CVQKD.V035 \
  --kernel-runtime native \
  --kernel-threads 4 \
  --max-seconds 5400 \
  --step-timeout 5400
```

Notes:
- Both scripts automatically resolve the pinned Lean `4.33.1` toolchain from `elan` / `PATH` (or a local `.toolchains/lean-4.33.1-*/` directory if present) and verify that `lean --version` matches `lean-toolchain`.
- Use `--resume` to continue an interrupted run; hashes of all sources, pins, and imported dependency objects are re-verified on resume and finalisation.
- Expect roughly 30–60 minutes for the single-worker strict source rebuild plus ~15–20 minutes for the full audit and 4-worker native kernel replay, depending on hardware.

---

## 3. Verifying source integrity against the checked snapshot

Every `.lean` file in `formal/` and the three pin files match the checked snapshot `d631a86be4cb49d044f788b438cf7a977be824d8` byte for byte. You can verify the recorded SHA-256 manifest in `evidence/source-hashes.json`:

```sh
python3 - <<'PY'
import hashlib, json
from pathlib import Path

manifest = json.loads(Path("evidence/source-hashes.json").read_text())
for rel, expected in manifest["files"].items():
    actual = hashlib.sha256(Path(rel).read_bytes()).hexdigest()
    assert actual == expected, f"Hash mismatch: {rel}"
print(f"Verified {len(manifest['files'])} files against snapshot {manifest['checked_source_revision']}.")
PY
```

---

## 4. Reproducing Table 1 and Figures 2–3

Requires Python 3.9+ and `numpy` (plus `matplotlib` for `--figures`):

```sh
python3 numerics/reproduce_numerics.py --table
python3 numerics/reproduce_numerics.py --figures --outdir numerics/output
```

Figure 1 is reproduced by `python3 paper/figures/generate_affine_holevo.py`.

---

## 5. Rebuilding the v0.36 manuscript PDF

Requires a standard TeX Live installation (`pdflatex` with `tikz`, `microtype`, `amsmath`, `hyperref`, `booktabs`, etc.):

```sh
cd paper
sh build.sh
```

This compiles `paper/paper.tex` cleanly with zero LaTeX warnings to `paper/paper.pdf` (33 pages), matching `paper/CVQKD_v0_36.pdf`.

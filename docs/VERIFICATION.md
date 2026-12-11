# Verification record and trust boundaries

## Checked formalisation summary

All 523 `.lean` source files under [`formal/`](../formal/) and the three pin files (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`) are preserved byte-for-byte from the checked verification snapshot `d631a86be4cb49d044f788b438cf7a977be824d8`.

The compact verification receipts retained in [`evidence/`](../evidence/) record the completed fresh-source campaign for target `CVQKD.V035`:

| Gate | Scope | Result | Retained artifact |
|---|---|---|---|
| Warning-strict fresh source compilation | 448 endpoint project modules (`-j1 -DautoImplicit=false -DwarningAsError=true`, no inherited project objects) | Passed (exit `0`) | [`evidence/FINAL.json`](../evidence/FINAL.json) |
| Source & pin byte identity | All 523 `.lean` files + 3 pin files | Recorded SHA-256 manifest | [`evidence/source-hashes.json`](../evidence/source-hashes.json) |
| Logical closure safety audit | All 8,741 project declarations (no `sorry`, `admit`, `unsafe`, or `partial` in logical closure) | Passed | [`evidence/FINAL.json`](../evidence/FINAL.json) |
| Actual `#print axioms` | All 8,741 project-owned declarations | Only `propext`, `Classical.choice`, `Quot.sound` | [`evidence/actual-print-axioms.log`](../evidence/actual-print-axioms.log) |
| Complete expression-graph axiom audit | 89,975-declaration compiled expression closure (SCC fixed point, independent of cached axiom reports) | Only `propext`, `Classical.choice`, `Quot.sound` | [`evidence/FINAL.json`](../evidence/FINAL.json) |
| Complete elaborated types | All 463 selected v0.35 declarations (no pretty-printer ellipsis) | Passed | [`docs/TYPES.md`](TYPES.md) |
| Official Lean kernel replay | All 448 project modules via pinned native `leanchecker` | Passed (exact module coverage) | [`evidence/FINAL.json`](../evidence/FINAL.json) |

## Trust boundaries

The following remain explicit trust boundaries and are **not** claimed as checked by this verification campaign:

1. **Pinned third-party dependencies:** Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`) and Physlib (`6a09b2d1761a0d4430083045a247eb121d8da260`) compiled `.olean` objects were imported from their pinned caches rather than rebuilt or kernel-replayed from source.
2. **Official Lean kernel and toolchain:** Replay uses the official Lean 4.33.1 kernel (`leanchecker`); no independently implemented external kernel check (e.g. Nanoda/ConLeche) is claimed for the `CVQKD.V035` endpoint closure.
3. **Compiler, runtime, and hardware:** Standard compiler/OS/hardware trust applies.
4. **Manuscript correspondence:** Identifying the Lean definitions and theorem statements with the prose and notation of manuscript v0.36 is an informal mathematical audit, not a kernel check.

## Reproducing locally

See [`REPRODUCE.md`](../REPRODUCE.md) for both the fast `lake build CVQKD.V035` + `scripts/verify_endpoints.lean` route and the full fresh-object rebuild and audit via `scripts/check_v035.py` and `scripts/check_v035_audit.py`. Multi-hundred-megabyte raw expression dumps from the original audit run are omitted from this lightweight release repository and can be regenerated deterministically using `scripts/check_v035_audit.py`.

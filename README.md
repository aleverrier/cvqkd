# Finite-key security of Gaussian-modulated CVQKD without active symmetrisation

Lean 4 formalisation and accompanying manuscript (**v0.36**) for composable finite-key security of Gaussian-modulated heterodyne continuous-variable quantum key distribution (CVQKD) against general coherent attacks without active global symmetrisation.

- **Paper (v0.36):** [CVQKD_v0_36.pdf](paper/CVQKD_v0_36.pdf) · [LaTeX sources](paper/)
- **Main Lean endpoints:** [`CVQKD.Main.finite_key_security`](formal/CVQKD/Main.lean) and [`CVQKD.Main.finite_key_security_grid`](formal/CVQKD/Main.lean) (unversioned aliases re-exporting [`CVQKD.V035.integrated_finite_key_security`](formal/CVQKD/V035/IntegratedSecurity.lean) and [`CVQKD.V035.integrated_finite_key_security_grid`](formal/CVQKD/V035/IntegratedSecurity.lean))
- **Documentation:** [Scope and hypotheses](docs/SCOPE.md) · [Complete elaborated Lean types](docs/TYPES.md) · [Verification record](docs/VERIFICATION.md) · [Reproduction guide](REPRODUCE.md)

## Main formalised theorem

The principal endpoints prove composable finite-key security and correctness for the complete batched prepare-and-measure protocol with normalised tangent-score parameter estimation and conservative coefficient rounding, against arbitrary whole-block trace-class CPTP attacks (`CVQKD.Channels.BlockChannel n E`) on the $n$-mode bosonic Fock space with arbitrary complete separable complex Eve spaces `E` and continuous measurement records.

Both actual final keys, the complete public transcript (announcing the privacy-amplification seed only on acceptance), both abort branches, and Eve's quantum register are retained without renormalising accepted states. Under the explicit protocol, parameter, and key-length hypotheses

$$\ell \le 2n - n\bar\chi - m - r - \Delta_{\mathrm{fin}} - 2\log_2(1/\varepsilon_{\mathrm{PA}}),$$

the half trace distance between the actual and ideal complete output states satisfies

$$\frac{1}{2}\bigl\|\rho_{\mathrm{actual}} - \rho_{\mathrm{ideal}}\bigr\|_1 \le \varepsilon_{\mathrm{red}} + 2^{-r} + \frac{\varepsilon_{\mathrm{PA}}}{2},$$

and the probability of acceptance with unequal final keys is at most $2^{-r}$.

All Gaussian amplitude certificates, optical de Finetti / energy-cutoff reductions, full-record witnesses, classical leakage bounds, and infinite-dimensional operator leftover-hashing bounds are constructed and proved in Lean rather than supplied as hypotheses.

> **Namespace note:** [`formal/CVQKD/Main.lean`](formal/CVQKD/Main.lean) provides clean unversioned aliases (`CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`) while keeping all 523 underlying `.lean` files under `formal/` and the dependency pins byte-for-byte identical to the checked formalisation snapshot `d631a86be4cb49d044f788b438cf7a977be824d8`. See [docs/SCOPE.md](docs/SCOPE.md).

## Quick verification

Install [elan](https://github.com/leanprover/elan) (which automatically selects the pinned toolchain `leanprover/lean4:v4.33.1` from [`lean-toolchain`](lean-toolchain)), then run:

```sh
lake exe cache get
lake build CVQKD.Main CVQKD.V035
lake env lean -DautoImplicit=false scripts/verify_endpoints.lean
lake env leanchecker CVQKD.Main
```

`scripts/verify_endpoints.lean` checks the principal theorem types and prints `#print axioms`, confirming dependence only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [REPRODUCE.md](REPRODUCE.md) for the full warning-strict 448-module rebuild, complete expression-graph axiom audit, and LaTeX paper build.

## Scope and boundaries

- **Checked finite-key scope:** The formal theorem covers the constructed tangent/PSD-rounded score family, ideal coherent-state preparation, ideal heterodyne detection, ideal authenticated classical communication, and arbitrary measurable deterministic decoders independent of the verification seed.
- **Outside the checked finite-key endpoint:** Equivalence between the proved witnessed operator entropy bound and an optimised scalar conditional min-entropy functional; the full asymptotic rate limit beyond polynomial growth of $c_{\mathrm{dF}}$ and vanishing per-signal penalties under explicit sequence hypotheses; general optimised Chernoff bounds; and certification of the v0.36 numerical table/curves or error-correcting code achievability. (An earlier concrete fixed-parameter finite-key instance of $22{,}123{,}320$ bits at $n = 10^8$ is checked in [`CVQKD.Batched.Application.corollary_P_1_fixed`](formal/CVQKD/Batched/Application.lean).)
- **Trust boundaries:** Pinned third-party `.olean` objects (Mathlib and Physlib) are imported via `lake-manifest.json`; a fresh source rebuild of those libraries and an independently implemented kernel replay are not claimed. Manuscript-to-Lean correspondence is an informal audit.

See [docs/SCOPE.md](docs/SCOPE.md) and [docs/VERIFICATION.md](docs/VERIFICATION.md) for full details.

## Repository layout

| Path | Contents |
|---|---|
| [`formal/`](formal/README.md) | Certified Lean 4 library (`CVQKD`, 523 frozen `.lean` files + `CVQKD/Main.lean` alias) |
| [`numerics/`](numerics/README.md) | Lightweight Python script reproducing Table 1, the $\varepsilon=10^{-80}$ check, and Figures 2–3 |
| [`paper/`](paper/README.md) | v0.36 manuscript LaTeX sources, figures, build script, and compiled PDF |
| [`docs/`](docs/SCOPE.md) | Exact theorem scope, complete elaborated types (`TYPES.md`), and verification record |
| [`evidence/`](evidence/README.md) | Frozen source SHA-256 manifest, compact final audit summary, and full `#print axioms` log (8,741 declarations) |
| [`scripts/`](scripts/) | Endpoint verifier and resumable full-closure source/kernel audit drivers |
| [`tools/proof-explorer/`](tools/proof-explorer/) | Expression-graph axiom exporter and SCC validator used by `scripts/check_v035_audit.py` |

## Licenses and citation

- **Code and Lean formalisation** (`formal/`, `scripts/`, `tools/`): [Apache License 2.0](LICENSE) (matching Mathlib and Physlib).
- **Manuscript and figures** (`paper/`): [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-PAPER).
- **Citation:** See [CITATION.cff](CITATION.cff).

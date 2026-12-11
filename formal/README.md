# Certified Lean 4 library (`CVQKD`)

This directory contains all 523 `.lean` source files of the `CVQKD` Lean 4 library, preserved byte-for-byte from the checked formalisation snapshot `d631a86be4cb49d044f788b438cf7a977be824d8`.

- **Root module:** [`CVQKD.lean`](CVQKD.lean) (all 523 modules)
- **v0.35 / v0.36 finite-key entry module:** [`CVQKD/V035.lean`](CVQKD/V035.lean) (448-module endpoint closure)
- **Principal theorems:** [`CVQKD/V035/IntegratedSecurity.lean`](CVQKD/V035/IntegratedSecurity.lean)
  - `CVQKD.V035.integrated_finite_key_security`
  - `CVQKD.V035.integrated_finite_key_security_grid`
- **Complete output contract:** [`CVQKD/V035/Output.lean`](CVQKD/V035/Output.lean) (`CVQKD.V035.native_output_contract`)
- **Witnessed pre-hash operator entropy:** [`CVQKD/V035/Entropy.lean`](CVQKD/V035/Entropy.lean) (`CVQKD.V035.normalized_good_prehash_witness`)
- **Concrete finite-key numerical instance ($22{,}123{,}320$ bits at $n = 10^8$):** [`CVQKD/Batched/Application.lean`](CVQKD/Batched/Application.lean) (`CVQKD.Batched.Application.corollary_P_1_fixed`)

## Policy

No `sorry`, `admit`, project axioms, `unsafe` proofs, `native_decide`, or experimental imports are permitted in this directory. See [../docs/SCOPE.md](../docs/SCOPE.md), [../docs/TYPES.md](../docs/TYPES.md), [../docs/VERIFICATION.md](../docs/VERIFICATION.md), and [../REPRODUCE.md](../REPRODUCE.md).

# Formalisation scope, assumptions, and remaining obligations

This note summarises what is kernel-checked in `formal/` and what lies outside the formalised finite-key endpoint. Manuscript-to-Lean correspondence is an informal mathematical audit separate from Lean kernel verification.

## 1. Principal checked finite-key endpoints

The main theorems live in [`formal/CVQKD/V035/IntegratedSecurity.lean`](../formal/CVQKD/V035/IntegratedSecurity.lean) (complete elaborated types in [`docs/TYPES.md`](TYPES.md)):

- `CVQKD.V035.integrated_finite_key_security`
- `CVQKD.V035.integrated_finite_key_security_grid`
- `CVQKD.V035.native_output_contract` ([`Output.lean`](../formal/CVQKD/V035/Output.lean))
- `CVQKD.V035.normalized_good_prehash_witness` ([`Entropy.lean`](../formal/CVQKD/V035/Entropy.lean))

### What is constructed and proved (not assumed)
1. **Exact prepare-and-measure ↔ entanglement-based transport** (`CVQKD.Channels`):
   - Whole-block Schrödinger CPTP attacks (`BlockChannel n E`) on the full trace class of the $n$-mode bosonic Fock space into `Bob ⊗ E`, for arbitrary complete separable complex Hilbert spaces `E` (no Gaussian, i.i.d., finite-rank, or dilation assumption).
   - Direct mixed-state source replacement (`mixed_sourceReplacement_density`, `nativeKernel_output`) with exact continuous-record Gaussian coherent-state preparation, ideal heterodyne detection, and $X = \bar{M}/\lambda$ record rescaling.
2. **Genuine trace norm and complete un-renormalised protocol outputs** (`CVQKD.TraceClass`, `CVQKD.Batched`):
   - `HermitianTC.traceNorm` is proved equal to the supremum of ordinary matrix trace norms over all finite orthonormal compressions (`norm_eq_sSup_finiteCompressionNorms`), with exact additivity over classical blocks (`diagonalAssembly_norm`).
   - Complete operational semantics of the batched protocol (`4 ∣ n`, finite radial/coefficient `Quantization` with $r_{\max} \ge \sqrt{n B_+}$, uniform $2n$-bit raw targets, $m$-bit linear syndrome, $r$-bit 2-universal verification tag whose seed is excluded by type from the measurable deterministic decoder, Alice's certified upper-score/energy test, and 2-universal privacy amplification).
   - Both actual keys, both abort branches, the full public transcript (announcing the PA seed only on acceptance), and Eve are retained without renormalising accepted states; idealisation copies abort blocks identically and preserves the exact accepted `(public transcript, E)` marginal.
3. **Gaussian Holevo majorant, symbolic rounding, and optical de Finetti reduction** (`CVQKD.HolevoScore`, `CVQKD.Operator`, `CVQKD.SecondSimplification`, `CVQKD.V035`):
   - Global concavity of the exact two-mode Gaussian Holevo function on the full complex physical covariance domain via an integral representation (`Majorant.lean`), explicit gradient/intercept (`MajorantGradient.lean`), and conservative symbolic grid rounding preserving PSD domination (`NormalizedRounding.lean`).
   - Exact concentration of the normalised residual score under the actual optical Gaussian law (`kappaMinus = 1 - √(2u/n)`), thermal spectral clipping (`exponent = n*chiBar + ((2+√2)√(nt) + t)/log 2`), U($n$)-invariant Gaussian de Finetti frame domination (`deFinettiCoefficient`), energy-cutoff photon truncation (`photonBallTail`), coherent synthesis, and projected recovery (`arbitraryProjectedReduction_sharp`).
4. **Classical leakage and infinite-dimensional operator Leftover Hash Lemma** (`CVQKD.Parallel.Extraction`, `CVQKD.V035Parallel.Classical`):
   - Operator-domination leftover hashing on arbitrary complete complex Hilbert spaces via finite orthonormal compression (`operator_leftover_hashing`), exact $m + r$ syndrome/verification leakage accounting, and tight joint-key distance bound $\varepsilon_{\mathrm{red}} + 2^{-r} + \varepsilon_{\mathrm{PA}}/2$ alongside mismatch probability $\le 2^{-r}$.

## 2. Explicit protocol and model hypotheses

The theorem takes as explicit hypotheses:
- Ideal coherent-state Gaussian modulation (`sourceParameter : Parameter`, $0 < \lambda < 1$) and ideal heterodyne detection.
- Ideal authenticated classical communication and fresh independent local randomness (raw target $Z$, verification seed $V$, privacy-amplification seed $F$).
- A fixed protocol `P : CVQKD.V035.Protocol n m r q V` supplying $4 \mid n$, $n > 0$, $r > 0$, $A_+, B_+, \tau > 0$, $r_{\max} \ge \sqrt{n B_+}$, a binary syndrome matrix $H$, a measurable deterministic decoder independent of the verification seed, and a 2-universal $r$-bit verification family.
- An independent 2-universal privacy-amplification hash family `(p, hash)` into a key space $K$ of cardinality $2^\ell$, with $\varepsilon_{\mathrm{PA}} > 0$ and the key-length inequality
  $$\ell \le 2n - n\bar\chi - m - r - \Delta_{\mathrm{fin}} - 2\log_2(1/\varepsilon_{\mathrm{PA}}).$$
- Admissible reduction parameters: $K \in \mathbb{N}$, $0 < \eta < 1$, $\varepsilon_{\mathrm{dF}} = \text{errorBound}(n, K, \eta) < 1$, $t > 0$, $0 < u < n/2$, an interior physical reference $g_*$, and a conservatively rounded score matching the tangent witness (`hround`, `hc`, `hcap` — discharged constructively by symbolic grid rounding in `integrated_finite_key_security_grid`).

This is a finite output-state security theorem; it does not formulate an arbitrary interactive universal-composability framework.

## 3. Items outside the checked finite-key endpoint

1. **Score family restriction:** `integrated_finite_key_security` specialises to the constructed tangent/PSD-rounded score family rather than quantifying over every abstract affine majorant. (The unnormalised endpoint `CVQKD.Batched.theorem_6_1` does accept an abstract global majorant hypothesis.)
2. **Optimised scalar conditional min-entropy:** [`CVQKD/V035/Entropy.lean`](../formal/CVQKD/V035/Entropy.lean) proves an explicit witnessed operator domination bound (`WitnessedMinEntropyBound`), not equivalence with an optimised scalar conditional min-entropy functional.
3. **Full asymptotic rate corollary:** [`CVQKD/V035/Asymptotic.lean`](../formal/CVQKD/V035/Asymptotic.lean) proves `deFinettiCoefficient_isBigO` ($O(n^4)$), `log_deFinettiCoefficient_div_tendsto_zero`, `deltaFin_logarithmic_div_tendsto_zero`, and logarithmic component-error decay *conditional on* eventual actual frame-error control (`∀ᶠ n, errorBound n (cutoff n) η ≤ 1/2`). Deriving that control and vanishing Gamma tails from strict cutoff ratios, announcement-precision $o(n^{-1/2})$ schedules, vanishing rounding/tangent limits to $R_\infty$, and vanishing $r, \varepsilon_{\mathrm{PA}}$ remain open formalisation obligations.
4. **General optimised Chernoff bounds:** Existing sources prove fixed-tilt Gamma/binomial bounds; general optimised KL/Gamma Chernoff formulas used in the numerical appendix are outside the formalised scope.
5. **v0.36 numerical illustrations and decoder achievability:** The v0.36 Table 1 example ($22{,}245{,}297$ bits via single final flooring, matching `numerics/reproduce_numerics.py`, or $22{,}245{,}296$ bits when rounding each budget deduction upward separately) and rate curves are informal outward-rounded numerical evaluations (not newly Lean-certified). An earlier fixed-parameter instance ($22{,}123{,}320$ bits at $n = 10^8$, $m = 140{,}025{,}480$) is separately certified in [`CVQKD.Batched.Application.corollary_P_1_fixed`](../formal/CVQKD/Batched/Application.lean). Honest acceptance probability and error-correcting code achievability are outside the security theorem.

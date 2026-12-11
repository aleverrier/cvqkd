import CVQKD.V035Parallel.Classical.Extraction
import CVQKD.HolevoScore.Kernel.SubnormalPrehash
import CVQKD.HolevoScore.Kernel.GoodDiagonal
import CVQKD.Batched.Native
import CVQKD.Integration.ThresholdFields

/-! The contributed classical extraction theorem applied to the existing
batched protocol. The same full-record witness supplies both approximation
and domination. Verification, good-map contraction and the m+r leakage
allowance are derived here; no second protocol or output state is introduced.
The complete actual abort output and actual retained marginal are preserved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace

namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

/-- Removing exactly the matching diagonal of a positive pair state costs
its actual mismatch mass in unhalved block norm. -/
theorem blockNorm_sub_copyKey_diagonal {Z E : Type*} [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Z × Z → HermitianTC E) (hρ : ∀ ab, Positive (ρ ab)) :
    blockNorm (fun ab => ρ ab - copyKey (fun z => ρ (z,z)) ab) = mismatchMass ρ := by
  unfold blockNorm mismatchMass
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : a = b
  · subst a
    simp only [copyKey, ite_true, sub_self, norm_zero]
  · simp only [copyKey, hab, ite_false, sub_zero]
    exact (hρ (a,b)).traceNorm_eq

end CVQKD.Security

namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction
  CVQKD.SecondSimplification CVQKD.Security CVQKD.Integration

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Full-record optical-to-classical interface, with unrestricted actual
input and the same subnormalised witness throughout. The contributed joint
extraction theorem is used on the actual two raw keys and full transcript.
The distinguishing norm is for the canonical complete batched output. -/
theorem fullRecord_joint_key_abort_bound
    {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hrm : (∫ xy, realTrace (real xy) ∂recordMeasure n) ≤ 1)
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (A d : ℝ) (hA : 0 ≤ A)
    (herr : (∫ xy, ‖P.test.event.indicator real xy - witness xy‖
      ∂recordMeasure n) ≤ d)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) :
    (1 / 2 : ℝ) * ‖actualFlaggedKeyState P p hash real -
      idealFlaggedKeyState P p hash real‖ ≤ d + (2 : ℝ) ^ (-(r : ℤ)) +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * P.prehashCoefficient A) := by
  have hri := hr.indicator P.test.measurable_event
  have hrpi : ∀ᵐ xy ∂recordMeasure n, Positive (P.test.event.indicator real xy) := by
    filter_upwards [hrp] with xy hxy
    by_cases ha : xy ∈ P.test.event
    · simpa only [Set.indicator_of_mem ha] using hxy
    · simp only [Set.indicator_of_notMem ha]
      exact positive_zero
  obtain ⟨hsp, hst, hWp, hWm, hWd, hd⟩ := P.fullWitness_prehash_subnormal
    hs hs0 hσ hσ0 hσ1 (P.test.event.indicator real) witness
    hri hw hrpi hwp hwm A d herr hdom
  have hsame : P.goodKernel.mapDensity (P.test.event.indicator real) (recordMeasure n) =
      P.goodKernel.mapDensity real (recordMeasure n) := P.goodKernel_virtual_indicator_eq real
  rw [hsame] at hd
  let good := fun z => diagonalAssembly (fun Q =>
    P.goodKernel.mapDensity real (recordMeasure n) (z,Q))
  let W := fun z => diagonalAssembly (fun Q =>
    P.goodKernel.mapDensity witness (recordMeasure n) (z,Q))
  let ref := diagonalAssembly (P.prehashReference s σ μ)
  have hadom (z : RawTargets n) : Positive (P.prehashCoefficient A • ref - W z) := by
    have he : diagonalAssembly (fun Q => P.prehashCoefficient A •
        P.prehashReference s σ μ Q - P.goodKernel.mapDensity witness (recordMeasure n) (z,Q)) =
        P.prehashCoefficient A • ref - W z := by
      rw [diagonalAssembly_sub, assembly_smul]
    rw [← he]
    apply diagonalAssembly_positive
    intro Q
    apply (operator_le_iff_positive_sub _ _).mp
    simpa only [map_smul] using hWd z Q
  have hdist : blockNorm (fun z => good z - W z) ≤ d := by
    simpa only [good, W, blockNorm, ← diagonalAssembly_sub, diagonalAssembly_norm,
      Fintype.sum_prod_type] using hd
  have hbad : blockNorm (fun ab => P.decodedBlocks real ab - copyKey good ab) ≤
      (2 : ℝ) ^ (-(r : ℤ)) := by
    have he := blockNorm_sub_copyKey_diagonal (P.decodedBlocks real)
      (P.decodedBlocks_positive hr hrp)
    simp_rw [P.decodedBlocks_diagonal] at he
    rw [he, P.decodedBlocks_mismatchMass hr hrp]
    exact P.actual_incorrectAccepted_mass_le hr hrp hrm
  have hj := CVQKD.V035Parallel.Classical.joint_extraction p hp hash hh ell hcard
    (P.decodedBlocks real) good W ref (P.prehashCoefficient A) d
    ((2 : ℝ) ^ (-(r : ℤ)))
    (fun z => diagonalAssembly_positive _ (fun Q => hWp (z,Q)))
    (diagonalAssembly_positive _ hsp)
    (by simpa only [ref, diagonalAssembly_trace] using hst)
    (by unfold KernelProtocol.prehashCoefficient; positivity) hadom
    (by simpa only [W, diagonalAssembly_trace, Fintype.sum_prod_type] using hWm)
    hdist hbad
  rw [complete_distance_transfer, P.actualFlagged_distance_eq_accepted,
    P.actualAccepted_distance_eq_joint]
  exact hj

/-- Compact exponent form of the same interface. The caller supplies the
full-record coefficient 2^b; leakage and verification remain derived.
The PA seed is independent, public only on acceptance, and kept in the output. -/
theorem fullRecord_joint_key_abort
    {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hrm : (∫ xy, realTrace (real xy) ∂recordMeasure n) ≤ 1)
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (b d : ℝ)
    (herr : (∫ xy, ‖P.test.event.indicator real xy - witness xy‖
      ∂recordMeasure n) ≤ d)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        (2 : ℝ) ^ b • operator (gaussianEveReference n s σ μ y))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (epsPA : ℝ) (hε : 0 < epsPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / epsPA)) :
    (1 / 2 : ℝ) * ‖actualFlaggedKeyState P p hash real -
      idealFlaggedKeyState P p hash real‖ ≤ d + (2 : ℝ) ^ (-(r : ℤ)) + epsPA / 2 := by
  have h := fullRecord_joint_key_abort_bound P hs hs0 hσ hσ0 hσ1 real witness
    hr hw hrp hwp hrm hwm ((2 : ℝ) ^ b) d (by positivity)
    herr hdom p hp hash hh ell hcard
  have hlen' : (ell : ℝ) ≤ 2 * (n : ℝ) - b - Real.logb 2 1 -
      (m : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / epsPA) := by
    simpa only [Real.logb_one, sub_zero] using hlen
  have hpa := manuscript_key_length_pa_bound ell n m r 1 b epsPA (by norm_num) hε hlen'
  simp only [one_mul] at hpa
  unfold KernelProtocol.prehashCoefficient at h
  linarith

end CVQKD.Batched

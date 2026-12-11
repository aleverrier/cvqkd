import CVQKD.SecondSimplification.SubnormalReference

/-! Exact mass of the continuous Gaussian--Eve reference.  The integration
is in the genuine Hermitian trace norm on arbitrary separable Eve; no finite
operator image, nonzero mass, or normalization of the fibers is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped ComplexOrder Classical
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Parallel.Reconciliation CVQKD.SecondSimplification

variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Integrating the continuous Gaussian record discards only that record:
the resulting operator is exactly the mixture of the original Eve fibers. -/
theorem gaussianReference_total_operator (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    densityIntegral (gaussianEveReference n s σ μ) volume = densityIntegral σ μ := by
  have hi := gaussianEveJoint_integrable_subnormal n hs hs0 hσ hσ0 hσ1
  have hp := gaussianEveJoint_positive n hs0 hσ0
  change densityIntegral (fun y => densityIntegral
    (fun l => gaussianDensity n (s l) y • σ l) μ) volume = _
  rw [densityIntegral_fubini_symm hi hp,
    CVQKD.SecondSimplification.densityIntegral_fubini hi hp]
  apply densityIntegral_congr_ae
  filter_upwards [hs0, hσ0] with l hl h0
  rw [densityIntegral_smul_fixed (σ l) h0 (integrable_gaussianDensity n hl)
    (Eventually.of_forall (gaussianDensity_nonneg n hl)), integral_gaussianDensity n hl,
    one_smul]

/-- Exact mass identity for the same continuous reference used in the
operator bound, including a reference of mass zero. -/
theorem gaussianReference_total_trace (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∫ y, realTrace (gaussianEveReference n s σ μ y) ∂volume) =
      ∫ l, realTrace (σ l) ∂μ := by
  have hσi : Integrable σ μ := (integrable_const (1 : ℝ)).mono' hσ (by
    filter_upwards [hσ0, hσ1] with l hp ht
    exact hp.traceNorm_eq.trans_le ht)
  rw [← densityIntegral_trace
    (gaussianEveReference_integrable_subnormal n hs hs0 hσ hσ0 hσ1)
    (gaussianEveReference_positive_subnormal n hs hs0 hσ hσ0 hσ1),
    gaussianReference_total_operator n hs hs0 hσ hσ0 hσ1,
    densityIntegral_trace hσi hσ0]

/-- The continuous reference is a subnormalised state, without postselection
or a division by the passing probability or any reference mass. -/
theorem gaussianReference_total_trace_le_one (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∫ y, realTrace (gaussianEveReference n s σ μ y) ∂volume) ≤ 1 := by
  rw [gaussianReference_total_trace n hs hs0 hσ hσ0 hσ1]
  have hi : Integrable σ μ := (integrable_const (1 : ℝ)).mono' hσ (by
    filter_upwards [hσ0, hσ1] with l hp ht
    exact hp.traceNorm_eq.trans_le ht)
  have h := integral_mono_ae (traceCLM.integrable_comp hi)
    (integrable_const (1 : ℝ)) hσ1
  change (∫ l, realTrace (σ l) ∂μ) ≤ ∫ _l : L, (1 : ℝ) ∂μ at h
  simpa using h

end CVQKD.V035

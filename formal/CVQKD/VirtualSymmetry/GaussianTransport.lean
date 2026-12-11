import CVQKD.VirtualSymmetry.GaussianReference

/-! Literal Gaussian mixtures after a proved finite-input channel. Hypotheses
on the generic map are discharged by the actual recovery and discard maps
in the final assembly. No infinite-output completeness is postulated. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {L I E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

def transportedGaussianReference (n : ℕ) (s : L → ℝ)
    (σ : L → FiniteReference (I := I)) (μ : Measure L)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E) (y : Outcome n) : HermitianTC E :=
  densityIntegral (fun l => gaussianDensity n (s l) y • Φ (σ l)) μ

omit [DecidableEq I] [SeparableSpace E] in
theorem transportedGaussianReference_fiber_integrable (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E) :
    ∀ᵐ y ∂volume, Integrable (fun l => gaussianDensity n (s l) y • Φ (σ l)) μ := by
  filter_upwards [(gaussian_reference_joint_integrable n hs hs0 hσ hσ0 hσ1).prod_left_ae]
    with y hy
  simpa only [map_smul] using Φ.integrable_comp hy

theorem transportedGaussianReference_eq_ae (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) :
    ∀ᵐ y ∂volume, transportedGaussianReference n s σ μ Φ y = Φ (finiteGaussianReference n s σ μ y) := by
  filter_upwards [(gaussian_reference_joint_integrable n hs hs0 hσ hσ0 hσ1).prod_left_ae]
    with y hy
  have hp : ∀ᵐ l ∂μ, Positive (Φ (gaussianDensity n (s l) y • σ l)) := by
    filter_upwards [hs0, hσ0] with l hl hpl
    exact hΦ _ (hpl.smul (gaussianDensity_nonneg n hl y))
  simpa only [transportedGaussianReference, finiteGaussianReference, map_smul] using
    densityIntegral_comp Φ hy hp

theorem transportedGaussianReference_integrable (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) :
    Integrable (transportedGaussianReference n s σ μ Φ) volume :=
  (Φ.integrable_comp (finiteGaussianReference_integrable n hs hs0 hσ hσ0 hσ1)).congr
    ((transportedGaussianReference_eq_ae n hs hs0 hσ hσ0 hσ1 Φ hΦ).mono fun _ h => h.symm)

theorem transportedGaussianReference_positive (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) :
    ∀ᵐ y ∂volume, Positive (transportedGaussianReference n s σ μ Φ y) := by
  filter_upwards [transportedGaussianReference_eq_ae n hs hs0 hσ hσ0 hσ1 Φ hΦ,
    finiteGaussianReference_positive n hs hs0 hσ hσ0 hσ1] with y hy hp
  rw [hy]
  exact hΦ _ hp

theorem transportedGaussianReference_trace (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E)
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T) :
    (∫ y, realTrace (transportedGaussianReference n s σ μ Φ y) ∂volume) = 1 := by
  calc
    _ = ∫ y, realTrace (finiteGaussianReference n s σ μ y) ∂volume := by
      apply integral_congr_ae
      filter_upwards [transportedGaussianReference_eq_ae n hs hs0 hσ hσ0 hσ1 Φ hΦ,
        finiteGaussianReference_positive n hs hs0 hσ hσ0 hσ1] with y hy hp
      rw [hy, ht _ hp]
    _ = 1 := finiteGaussianReference_trace n hs hs0 hσ hσ0 hσ1

omit [IsProbabilityMeasure μ] [DecidableEq I] [SeparableSpace E] in
theorem transported_reference_normalized {σ : L → FiniteReference (I := I)}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E)
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T) :
    AEStronglyMeasurable (fun l => Φ (σ l)) μ ∧
      (∀ᵐ l ∂μ, Positive (Φ (σ l)) ∧ realTrace (Φ (σ l)) = 1) := by
  refine ⟨Φ.continuous.comp_aestronglyMeasurable hσ, ?_⟩
  filter_upwards [hσ0, hσ1] with l h0 h1
  exact ⟨hΦ _ h0, (ht _ h0).trans h1⟩

end CVQKD.VirtualSymmetry

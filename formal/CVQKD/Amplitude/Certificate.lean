import CVQKD.Amplitude.ClippingEstimate

/-! A specialized aligned-amplitude interface and its actual Gaussian
construction. The original density-only certificate is preserved unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

/-- The interface records the actual phases, not arbitrary square roots of
density matrices. Every analytic field is supplied by the constructor below. -/
structure AmplitudeCertificates (n : ℕ) (η : ℝ) (A : Set (Records n)) (ε b : ℝ) where
  witness : ParameterMatrix → Records n → CanonicalCopy n
  reference : ParameterMatrix → HermitianTC (CanonicalCopy n)
  width : ParameterMatrix → ℝ
  witness_memLp : MemLp (fun p : ParameterMatrix × Records n => witness p.1 p.2) 2
    ((normalizedMeasure n η).prod (recordMeasure n))
  witness_support : ∀ Λ z, z ∉ A → witness Λ z = 0
  reference_measurable : AEStronglyMeasurable reference (normalizedMeasure n η)
  reference_positive : ∀ᵐ Λ ∂normalizedMeasure n η, Positive (reference Λ)
  reference_trace : ∀ᵐ Λ ∂normalizedMeasure n η, realTrace (reference Λ) = 1
  width_measurable : Measurable width
  width_positive : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < width Λ
  component_error : ∀ᵐ Λ ∂normalizedMeasure n η,
    (∫ z, ‖componentAmplitude n A Λ z - witness Λ z‖ ^ 2 ∂recordMeasure n) ≤ ε
  component_domination : ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
    operator (densityIntegral (fun x => rankOneHermitian (witness Λ (x,y))) volume) ≤
      ((2 : ℝ) ^ b * gaussianDensity n (width Λ) y) • operator (reference Λ)

/-- The existing direct spectral cap gives marginal domination without
invoking a density-disturbance theorem or generic domination transfer. -/
theorem continuousClipping_domination (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {α β : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (y : Outcome n) :
    operator (densityIntegral (fun x => continuousClippingWitness n A Λ α β (x,y)) volume) ≤
      ((β / α) * gaussianDensity n (bobVariance Λ) y) •
        operator (continuousClippingReference n Λ α) := by
  let F := lowerClipFilter α (eveMarginal n Λ)
  let G := fun y => upperClipFilter β (bobConditional n Λ y)
  let J := sandwichMap
    (cfc (fun x : ℝ => 1 / Real.sqrt (max α x)) (operator (eveMarginal n Λ))) (eveMarginal n Λ)
  have hF := clipping_F_contraction α (operator (eveMarginal n Λ))
  have hJ := clipping_J_bounds hα hα1 (eveMarginal_positive n hn Λ hΛ) (eveMarginal_trace n hn Λ hΛ)
  have hfull := fullWitness_domination n hn Λ hΛ F hF.1 hJ.1
    (clipping_J_operator hα (eveMarginal_positive n hn Λ hΛ)) hβ.le hJ.2.2.2.1 hJ.2.2.2.2
    (fun y => (clipping_G_caps hβ (bobConditional_positive n hn Λ hΛ y)).2) y
  change operator (densityIntegral (fun x => acceptedWitness n A Λ F G (x,y)) volume) ≤
    ((β / α) * gaussianDensity n (bobVariance Λ) y) • operator (reference J)
  apply le_trans _ hfull
  exact densityIntegral_operator_mono (acceptedWitness_fiber_integrable n hn hA Λ hΛ F G y)
    (fullWitness_fiber_integrable n hn Λ hΛ F G y)
    (Eventually.of_forall (fun x => indicator_positive (fullWitness_positive n Λ F G) A (x,y)))
    (Eventually.of_forall (fun x => fullWitness_positive n Λ F G (x,y)))
    (Eventually.of_forall (fun x => indicator_operator_le (fullWitness_positive n Λ F G) A (x,y)))

theorem clippedComponentAmplitude_domination (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u chiBar : ℝ) (ht : 0 < t) (lo hi : Fin 4 → ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u lo hi → componentCovarianceHolevoBits Λ ≤ chiBar) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => rankOneHermitian (clippedComponentAmplitude n t u lo hi Λ (x,y))) volume) ≤
        ((2 : ℝ) ^ certificateExponent n chiBar t * gaussianDensity n (bobVariance Λ) y) •
          operator (totalClippingReference n Λ (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t)) := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  apply Eventually.of_forall
  intro y
  have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t) :=
    ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
  have hg := gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  have href : 0 ≤ operator (totalClippingReference n Λ
      (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t)) :=
    (nonneg_iff_isPositive _).mpr (totalClippingReference_normalized n (by omega) Λ _ _).1
  simp only [clippedComponentAmplitude_density]
  by_cases hconf : componentParameters Λ ∈ confidenceSet n u lo hi
  · have hd := continuousClipping_domination n (by omega) (measurableSet_gramAcceptance n lo hi)
      Λ hΛ (show 0 < actualLowerThreshold n Λ t from Real.exp_pos _) (actualLowerThreshold_le_one n Λ hΛ ht)
      (show 0 < actualUpperThreshold n Λ t from Real.exp_pos _) y
    have hd' : operator (densityIntegral (fun x => confidenceSelectedWitness n t u lo hi Λ (x,y)) volume) ≤
        ((actualUpperThreshold n Λ t / actualLowerThreshold n Λ t) * gaussianDensity n (bobVariance Λ) y) •
          operator (totalClippingReference n Λ (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t)) := by
      simpa only [confidenceSelectedWitness, if_pos hconf, totalClippingWitness,
        totalClippingReference, if_pos hv] using hd
    exact hd'.trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (actual_threshold_ratio_le n Λ hΛ chiBar t (hchi Λ hΛ hconf)) hg) href)
  · simp only [confidenceSelectedWitness, if_neg hconf, densityIntegral_zero, map_zero]
    exact smul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hg) href

end CVQKD.Amplitude

namespace CVQKD.Integration
open CVQKD.Amplitude CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly
  CVQKD.Fock CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Operator

/-- Actual Gaussian amplitude certificate: the spectral loss, aligned
measurability, false acceptance and normalized references are all discharged. -/
def actualAmplitudeCertificates (n : ℕ) (hn : 4 ≤ n) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (t u chiBar : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2) (lo hi : Fin 4 → ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u lo hi → componentCovarianceHolevoBits Λ ≤ chiBar) :
    AmplitudeCertificates n η (gramAcceptance n lo hi)
      (amplitudeError t u) (certificateExponent n chiBar t) where
  witness := clippedComponentAmplitude n t u lo hi
  reference := fun Λ => totalClippingReference n Λ (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t)
  width := bobVariance
  witness_memLp := clippedComponentAmplitude_memLp_joint n hn hη0 hη1 t u lo hi
  witness_support := by
    intro Λ z hz
    unfold clippedComponentAmplitude
    split_ifs <;> simp only [Set.indicator_of_notMem hz]
  reference_measurable := totalClippingReference_measurable n hn hη0 hη1
    (actual_thresholds_measurable n t).1 (actual_thresholds_measurable n t).2
  reference_positive := Eventually.of_forall (fun Λ => (totalClippingReference_normalized n (by omega) Λ _ _).1)
  reference_trace := Eventually.of_forall (fun Λ => (totalClippingReference_normalized n (by omega) Λ _ _).2)
  width_measurable := actual_covariance_measurable.2.1
  width_positive := (ae_parameter_posDef n hη1).mono
    (fun Λ hΛ => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  component_error := actualClippedAmplitude_error n hn hη1 t u ht hu hun lo hi
  component_domination := clippedComponentAmplitude_domination n hn hη1 t u chiBar ht lo hi hchi

end CVQKD.Integration

import CVQKD.SecondSimplification.Certificate
import CVQKD.ThreeStatistic.Confidence
import CVQKD.SecondSimplification.Reference
import CVQKD.SecondSimplification.AveragedAmplitude
import CVQKD.SecondSimplification.Thresholds
import CVQKD.SecondSimplification.GaussianIntegration

/-! Complete actual Gaussian amplitude certificate with the original Eve
reference, the averaged error, and one-factor conditional threshold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.ThreeStatistic
open CVQKD.SecondSimplification CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification
  CVQKD.Resolution CVQKD.Operator CVQKD.Integration
  CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

def componentError3 (t u : ℝ) : ℝ := max (2 * Real.exp (-t)) (8 * Real.exp (-u))

def selectedAmplitude3 (n : ℕ) (t u : ℝ) (lo hi : Fin 3 → ℝ)
    (Λ : ParameterMatrix) (z : Records n) : CanonicalCopy n :=
  if componentParameters Λ ∈ confidenceSet3 n u lo hi then
    if clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) then
      (gramAcceptance3 n lo hi).indicator (filteredAmplitude n t Λ) z
    else 0
  else 0

theorem selectedAmplitude3_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t u : ℝ) (lo hi : Fin 3 → ℝ) :
    MemLp (fun p : ParameterMatrix × Records n => selectedAmplitude3 n t u lo hi p.1 p.2) 2
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hv : MeasurableSet {p : ParameterMatrix × Records n |
      clippingAdmissible p.1 (actualLowerThreshold n p.1 t) (conditionalThreshold n p.1 t)} :=
    (clippingAdmissible_measurable (lowerThreshold_measurable n t)
      (conditionalThreshold_measurable n t)).preimage measurable_fst
  have hc : MeasurableSet {p : ParameterMatrix × Records n |
      componentParameters p.1 ∈ confidenceSet3 n u lo hi} :=
    (measurableSet_component_mem_confidence3 n u lo hi).preimage measurable_fst
  exact (((filteredAmplitude_memLp_joint n hn hη0 hη1 t).indicator
    ((measurableSet_gramAcceptance3 n lo hi).preimage measurable_snd)).indicator hv).indicator hc

theorem selectedAmplitude3_error (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (lo hi : Fin 3 → ℝ) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentAmplitude n (gramAcceptance3 n lo hi) Λ z -
        selectedAmplitude3 n t u lo hi Λ z‖ ^ 2 ∂recordMeasure n) ≤ componentError3 t u := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  by_cases hconf : componentParameters Λ ∈ confidenceSet3 n u lo hi
  · have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) :=
      ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
    obtain ⟨hw, he⟩ := filteredAmplitude_error n (by omega) Λ hΛ ht
    have hv₀ := acceptedAmplitude_memLp n MeasurableSet.univ (componentVector n Λ)
    have h := indicator_sq_error_integral_le (measurableSet_gramAcceptance3 n lo hi) hv₀ hw
    have heq : componentAmplitude n (gramAcceptance3 n lo hi) Λ =
        (gramAcceptance3 n lo hi).indicator (componentAmplitude n Set.univ Λ) := by
      simp only [componentAmplitude, acceptedAmplitude, Set.indicator_univ]
    simp only [selectedAmplitude3, if_pos hconf, if_pos hv, heq]
    exact (h.trans he).trans (le_max_left _ _)
  · have he := actual_accepted_component_trace_bound3 n hu hun lo hi Λ hΛ hconf
    simp only [selectedAmplitude3, if_neg hconf, sub_zero]
    have heq (z : Records n) : ‖componentAmplitude n (gramAcceptance3 n lo hi) Λ z‖ ^ 2 =
        realTrace (componentDensity n (gramAcceptance3 n lo hi) Λ z) := by
      rw [← componentAmplitude_density, rankOneHermitian_trace]
    simp only [heq]
    exact he.trans (le_max_right _ _)

theorem selectedAmplitude3_domination (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u chiBar : ℝ) (ht : 0 < t) (lo hi : Fin 3 → ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet3 n u lo hi → componentCovarianceHolevoBits Λ ≤ chiBar) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => rankOneHermitian (selectedAmplitude3 n t u lo hi Λ (x,y))) volume) ≤
        ((2 : ℝ) ^ exponent n chiBar t * gaussianDensity n (bobVariance Λ) y) •
          operator (eveMarginal n Λ) := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  apply Eventually.of_forall
  intro y
  have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) :=
    ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
  have hg := gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  have href : 0 ≤ operator (eveMarginal n Λ) :=
    (nonneg_iff_isPositive _).mpr (eveMarginal_positive n (by omega) Λ hΛ)
  by_cases hconf : componentParameters Λ ∈ confidenceSet3 n u lo hi
  · simp only [selectedAmplitude3, if_pos hconf, if_pos hv, filteredAmplitude_accepted_density]
    have hd := actual_filtered_marginal_domination n (by omega) (measurableSet_gramAcceptance3 n lo hi)
      Λ hΛ (show 0 < actualLowerThreshold n Λ t from Real.exp_pos _)
      (show 0 < conditionalThreshold n Λ t from Real.exp_pos _) y
    exact hd.trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (threshold_ratio_le n Λ hΛ chiBar t (hchi Λ hΛ hconf)) hg) href)
  · simp only [selectedAmplitude3, if_neg hconf, rankOne_zero, densityIntegral_zero, map_zero]
    exact smul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hg) href

def actualCertificates3 (n : ℕ) (hn : 4 ≤ n) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (t u chiBar : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2) (lo hi : Fin 3 → ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet3 n u lo hi → componentCovarianceHolevoBits Λ ≤ chiBar) :
    AmplitudeCertificates n η (gramAcceptance3 n lo hi)
      (componentError3 t u) (exponent n chiBar t) where
  witness := selectedAmplitude3 n t u lo hi
  reference := eveMarginal n
  width := bobVariance
  witness_memLp := selectedAmplitude3_memLp_joint n hn hη0 hη1 t u lo hi
  witness_support := by
    intro Λ z hz
    unfold selectedAmplitude3
    split_ifs <;> simp only [Set.indicator_of_notMem hz]
  reference_measurable := eveMarginal_measurable_bochner n hn hη0 hη1
  reference_positive := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    eveMarginal_positive n (by omega) Λ hΛ
  reference_trace := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    eveMarginal_trace n (by omega) Λ hΛ
  width_measurable := actual_covariance_measurable.2.1
  width_positive := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  component_error := selectedAmplitude3_error n hn hη1 t u ht hu hun lo hi
  component_domination := selectedAmplitude3_domination n hn hη1 t u chiBar ht lo hi hchi


/-- Only the confidence branch changes; this also transfers old conservative error bounds. -/
theorem componentError3_le_componentError (t u : ℝ) :
    componentError3 t u ≤ CVQKD.SecondSimplification.componentError t u := by
  unfold componentError3 CVQKD.SecondSimplification.componentError
  exact max_le_max le_rfl (by nlinarith [Real.exp_pos (-u)])

theorem componentError3_nonneg (t u : ℝ) : 0 ≤ componentError3 t u := by
  unfold componentError3
  positivity

end CVQKD.ThreeStatistic

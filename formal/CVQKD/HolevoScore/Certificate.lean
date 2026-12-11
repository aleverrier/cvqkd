import CVQKD.SecondSimplification.Certificate
import CVQKD.HolevoScore.Concentration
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
namespace CVQKD.HolevoScore
open CVQKD.SecondSimplification CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification
  CVQKD.Resolution CVQKD.Operator CVQKD.Integration
  CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

variable (M : Score)

def componentError (t u : ℝ) : ℝ := max (2 * Real.exp (-t)) (Real.exp (-u))

def selectedAmplitude (n : ℕ) (t u : ℝ) (A B tau : ℝ)
    (Λ : ParameterMatrix) (z : Records n) : CanonicalCopy n :=
  if componentParameters Λ ∈ M.region n u tau then
    if clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) then
      (M.acceptance n A B tau).indicator (filteredAmplitude n t Λ) z
    else 0
  else 0

theorem selectedAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t u : ℝ) (A B tau : ℝ) :
    MemLp (fun p : ParameterMatrix × Records n => selectedAmplitude M n t u A B tau p.1 p.2) 2
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hv : MeasurableSet {p : ParameterMatrix × Records n |
      clippingAdmissible p.1 (actualLowerThreshold n p.1 t) (conditionalThreshold n p.1 t)} :=
    (clippingAdmissible_measurable (lowerThreshold_measurable n t)
      (conditionalThreshold_measurable n t)).preimage measurable_fst
  have hc : MeasurableSet {p : ParameterMatrix × Records n |
      componentParameters p.1 ∈ M.region n u tau} :=
    ((M.measurableSet_region n u tau).preimage measurable_componentParameters).preimage measurable_fst
  exact (((filteredAmplitude_memLp_joint n hn hη0 hη1 t).indicator
    ((M.measurableSet_acceptance n A B tau).preimage measurable_snd)).indicator hv).indicator hc

theorem selectedAmplitude_error (hM : M.psd) (hne : 0 < M.mA+M.mB) (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (A B tau : ℝ) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
        selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤ componentError t u := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  by_cases hconf : componentParameters Λ ∈ M.region n u tau
  · have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) :=
      ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
    obtain ⟨hw, he⟩ := filteredAmplitude_error n (by omega) Λ hΛ ht
    have hv₀ := acceptedAmplitude_memLp n MeasurableSet.univ (componentVector n Λ)
    have h := indicator_sq_error_integral_le (M.measurableSet_acceptance n A B tau) hv₀ hw
    have heq : componentAmplitude n (M.acceptance n A B tau) Λ =
        (M.acceptance n A B tau).indicator (componentAmplitude n Set.univ Λ) := by
      simp only [componentAmplitude, acceptedAmplitude, Set.indicator_univ]
    simp only [selectedAmplitude, if_pos hconf, if_pos hv, heq]
    exact (h.trans he).trans (le_max_left _ _)
  · have he := M.actual_accepted_trace_bound hM hne n hu hun A B tau Λ hΛ hconf
    simp only [selectedAmplitude, if_neg hconf, sub_zero]
    have heq (z : Records n) : ‖componentAmplitude n (M.acceptance n A B tau) Λ z‖ ^ 2 =
        realTrace (componentDensity n (M.acceptance n A B tau) Λ z) := by
      rw [← componentAmplitude_density, rankOneHermitian_trace]
    simp only [heq]
    exact he.trans (le_max_right _ _)

theorem selectedAmplitude_domination (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u chiBar : ℝ) (ht : 0 < t) (A B tau : ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ M.region n u tau → componentCovarianceHolevoBits Λ ≤ chiBar) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => rankOneHermitian (selectedAmplitude M n t u A B tau Λ (x,y))) volume) ≤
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
  by_cases hconf : componentParameters Λ ∈ M.region n u tau
  · simp only [selectedAmplitude, if_pos hconf, if_pos hv, filteredAmplitude_accepted_density]
    have hd := actual_filtered_marginal_domination n (by omega) (M.measurableSet_acceptance n A B tau)
      Λ hΛ (show 0 < actualLowerThreshold n Λ t from Real.exp_pos _)
      (show 0 < conditionalThreshold n Λ t from Real.exp_pos _) y
    exact hd.trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (threshold_ratio_le n Λ hΛ chiBar t (hchi Λ hΛ hconf)) hg) href)
  · simp only [selectedAmplitude, if_neg hconf, rankOne_zero, densityIntegral_zero, map_zero]
    exact smul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hg) href

def actualCertificates (hM : M.psd) (hne : 0 < M.mA+M.mB) (n : ℕ) (hn : 4 ≤ n) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (t u chiBar : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2) (A B tau : ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ M.region n u tau → componentCovarianceHolevoBits Λ ≤ chiBar) :
    AmplitudeCertificates n η (M.acceptance n A B tau)
      (componentError t u) (exponent n chiBar t) where
  witness := selectedAmplitude M n t u A B tau
  reference := eveMarginal n
  width := bobVariance
  witness_memLp := selectedAmplitude_memLp_joint M n hn hη0 hη1 t u A B tau
  witness_support := by
    intro Λ z hz
    unfold selectedAmplitude
    split_ifs <;> simp only [Set.indicator_of_notMem hz]
  reference_measurable := eveMarginal_measurable_bochner n hn hη0 hη1
  reference_positive := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    eveMarginal_positive n (by omega) Λ hΛ
  reference_trace := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    eveMarginal_trace n (by omega) Λ hΛ
  width_measurable := actual_covariance_measurable.2.1
  width_positive := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  component_error := selectedAmplitude_error M hM hne n hn hη1 t u ht hu hun A B tau
  component_domination := selectedAmplitude_domination M n hn hη1 t u chiBar ht A B tau hchi


theorem componentError_nonneg (t u : ℝ) : 0 ≤ componentError t u := by
  unfold componentError
  positivity

end CVQKD.HolevoScore

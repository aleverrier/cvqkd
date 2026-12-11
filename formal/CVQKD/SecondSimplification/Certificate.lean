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
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification
  CVQKD.Resolution CVQKD.Operator CVQKD.Integration
  CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

def upperFilter (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (y : Outcome n) :
    CanonicalCopy n →L[ℂ] CanonicalCopy n :=
  upperClipFilter (conditionalThreshold n Λ t) (bobConditional n Λ y)

def filteredAmplitude (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (z : Records n) :
    CanonicalCopy n :=
  lowerAmplitudeFilter n t Λ (upperFilter n t Λ z.2 (componentAmplitude n Set.univ Λ z))

def selectedAmplitude (n : ℕ) (t u : ℝ) (lo hi : Fin 4 → ℝ)
    (Λ : ParameterMatrix) (z : Records n) : CanonicalCopy n :=
  if componentParameters Λ ∈ confidenceSet n u lo hi then
    if clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) then
      (gramAcceptance n lo hi).indicator (filteredAmplitude n t Λ) z
    else 0
  else 0

theorem upperFilter_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => upperFilter n t p.1 p.2)
      ((normalizedMeasure n η).prod volume) :=
  conditionalFilter_measurable_joint_bochner n hn hη0 hη1
    (conditionalThreshold_measurable n t).aestronglyMeasurable
    (Eventually.of_forall (fun _ => Real.exp_pos _))

/-- Joint square integrability follows from the literal aligned vector field
and two bounded contractions, without constructing a reference or normalizer. -/
theorem filteredAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    MemLp (fun p : ParameterMatrix × Records n => filteredAmplitude n t p.1 p.2) 2
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hv := componentAmplitude_memLp_joint n hn hη0 hη1 (A := Set.univ) MeasurableSet.univ
  have hG : AEStronglyMeasurable
      (fun p : ParameterMatrix × Records n => upperFilter n t p.1 p.2.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) :=
    bobField_lift_measurable (upperFilter_measurable_joint n hn hη0 hη1 t)
  have hvG := memLp_apply_contraction hG hv (Eventually.of_forall fun p =>
    positiveContraction_norm_le _
      (clipping_G_contraction (show 0 < conditionalThreshold n p.1 t from Real.exp_pos _) _).1
      (clipping_G_contraction (show 0 < conditionalThreshold n p.1 t from Real.exp_pos _) _).2)
  exact memLp_apply_contraction (lowerAmplitudeFilter_measurable_bochner n hn hη0 hη1 t).comp_fst hvG
    (Eventually.of_forall fun p => positiveContraction_norm_le _
      (clipping_F_contraction (actualLowerThreshold n p.1 t) _).1
      (clipping_F_contraction (actualLowerThreshold n p.1 t) _).2)

theorem selectedAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t u : ℝ) (lo hi : Fin 4 → ℝ) :
    MemLp (fun p : ParameterMatrix × Records n => selectedAmplitude n t u lo hi p.1 p.2) 2
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hv : MeasurableSet {p : ParameterMatrix × Records n |
      clippingAdmissible p.1 (actualLowerThreshold n p.1 t) (conditionalThreshold n p.1 t)} :=
    (clippingAdmissible_measurable (lowerThreshold_measurable n t)
      (conditionalThreshold_measurable n t)).preimage measurable_fst
  have hc : MeasurableSet {p : ParameterMatrix × Records n |
      componentParameters p.1 ∈ confidenceSet n u lo hi} :=
    (measurableSet_component_mem_confidence n u lo hi).preimage measurable_fst
  exact (((filteredAmplitude_memLp_joint n hn hη0 hη1 t).indicator
    ((measurableSet_gramAcceptance n lo hi).preimage measurable_snd)).indicator hv).indicator hc

/-- Literal accepted density identity; both honest records and the actual
aligned amplitude phases are preserved. -/
theorem filteredAmplitude_accepted_density (n : ℕ) (t : ℝ) (A : Set (Records n))
    (Λ : ParameterMatrix) (z : Records n) :
    rankOneHermitian (A.indicator (filteredAmplitude n t Λ) z) =
      continuousClippingWitness n A Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) z := by
  rw [rankOne_indicator]
  change A.indicator (fun x => rankOneHermitian (filteredAmplitude n t Λ x)) z =
    A.indicator (fullWitness n Λ (lowerAmplitudeFilter n t Λ) (upperFilter n t Λ)) z
  refine congrFun (Set.indicator_congr (fun z _ => ?_)) z
  rw [show fullWitness n Λ (lowerAmplitudeFilter n t Λ) (upperFilter n t Λ) z =
      sandwichMap (lowerAmplitudeFilter n t Λ)
        (sandwichMap (upperFilter n t Λ z.2) (componentDensity n Set.univ Λ z)) from rfl,
    ← componentAmplitude_density, sandwichMap_rankOneHermitian, sandwichMap_rankOneHermitian]
  rfl

/-- The actual Gaussian filtered component has total squared-amplitude error
at most 2 exp(-t).  Commutation comes from its literal CFC definition. -/
theorem filteredAmplitude_error (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {t : ℝ} (ht : 0 < t) :
    MemLp (filteredAmplitude n t Λ) 2 (recordMeasure n) ∧
    (∫ z, ‖componentAmplitude n Set.univ Λ z - filteredAmplitude n t Λ z‖ ^ 2
      ∂recordMeasure n) ≤ 2 * Real.exp (-t) := by
  have hb : 0 < conditionalThreshold n Λ t := Real.exp_pos _
  have hF := clipping_F_contraction (actualLowerThreshold n Λ t) (operator (eveMarginal n Λ))
  have hG := fun y => clipping_G_contraction hb (operator (bobConditional n Λ y))
  have hGR (y : Outcome n) : Commute (upperFilter n t Λ y) (operator (bobConditional n Λ y)) :=
    (Commute.refl (operator (bobConditional n Λ y))).cfc_real _
  have h := actual_full_amplitude_error n hn Λ hΛ (lowerAmplitudeFilter n t Λ) hF.1 hF.2
    (conditionalFilter_measurable_bochner n hn Λ hΛ hb)
    (fun y => (hG y).1) (fun y => (hG y).2) hGR
    (fun y => (clipping_G_caps hb (bobConditional_positive n hn Λ hΛ y)).1)
    (actual_eve_lower_filterLoss_le n hn Λ hΛ ht)
    (weighted_conditional_loss_le n hn Λ hΛ ht)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

/-- Gamma and its complement are disjoint parameter branches.  Each branch
is bounded separately before taking their maximum under the actual law. -/
theorem selectedAmplitude_error (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (lo hi : Fin 4 → ℝ) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentAmplitude n (gramAcceptance n lo hi) Λ z -
        selectedAmplitude n t u lo hi Λ z‖ ^ 2 ∂recordMeasure n) ≤ componentError t u := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  by_cases hconf : componentParameters Λ ∈ confidenceSet n u lo hi
  · have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) :=
      ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
    obtain ⟨hw, he⟩ := filteredAmplitude_error n (by omega) Λ hΛ ht
    have hv₀ := acceptedAmplitude_memLp n MeasurableSet.univ (componentVector n Λ)
    have h := indicator_sq_error_integral_le (measurableSet_gramAcceptance n lo hi) hv₀ hw
    have heq : componentAmplitude n (gramAcceptance n lo hi) Λ =
        (gramAcceptance n lo hi).indicator (componentAmplitude n Set.univ Λ) := by
      simp only [componentAmplitude, acceptedAmplitude, Set.indicator_univ]
    simp only [selectedAmplitude, if_pos hconf, if_pos hv, heq]
    exact (h.trans he).trans (le_max_left _ _)
  · have he := actual_accepted_component_trace_bound n hu hun lo hi Λ hΛ hconf
    simp only [selectedAmplitude, if_neg hconf, sub_zero]
    have heq (z : Records n) : ‖componentAmplitude n (gramAcceptance n lo hi) Λ z‖ ^ 2 =
        realTrace (componentDensity n (gramAcceptance n lo hi) Λ z) := by
      rw [← componentAmplitude_density, rankOneHermitian_trace]
    simp only [heq]
    exact he.trans (le_max_right _ _)

theorem selectedAmplitude_domination (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u chiBar : ℝ) (ht : 0 < t) (lo hi : Fin 4 → ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u lo hi → componentCovarianceHolevoBits Λ ≤ chiBar) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => rankOneHermitian (selectedAmplitude n t u lo hi Λ (x,y))) volume) ≤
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
  by_cases hconf : componentParameters Λ ∈ confidenceSet n u lo hi
  · simp only [selectedAmplitude, if_pos hconf, if_pos hv, filteredAmplitude_accepted_density]
    have hd := actual_filtered_marginal_domination n (by omega) (measurableSet_gramAcceptance n lo hi)
      Λ hΛ (show 0 < actualLowerThreshold n Λ t from Real.exp_pos _)
      (show 0 < conditionalThreshold n Λ t from Real.exp_pos _) y
    exact hd.trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (threshold_ratio_le n Λ hΛ chiBar t (hchi Λ hΛ hconf)) hg) href)
  · simp only [selectedAmplitude, if_neg hconf, rankOne_zero, densityIntegral_zero, map_zero]
    exact smul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hg) href

/-- All analytic and optical obligations are discharged for the original
Eve marginal and the actual selected amplitude under the normalized parameter law. -/
def actualCertificates (n : ℕ) (hn : 4 ≤ n) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (t u chiBar : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2) (lo hi : Fin 4 → ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u lo hi → componentCovarianceHolevoBits Λ ≤ chiBar) :
    AmplitudeCertificates n η (gramAcceptance n lo hi)
      (componentError t u) (exponent n chiBar t) where
  witness := selectedAmplitude n t u lo hi
  reference := eveMarginal n
  width := bobVariance
  witness_memLp := selectedAmplitude_memLp_joint n hn hη0 hη1 t u lo hi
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
  component_error := selectedAmplitude_error n hn hη1 t u ht hu hun lo hi
  component_domination := selectedAmplitude_domination n hn hη1 t u chiBar ht lo hi hchi

end CVQKD.SecondSimplification

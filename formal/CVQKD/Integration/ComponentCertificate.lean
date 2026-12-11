import CVQKD.Integration.ThresholdFields
import CVQKD.Parallel.Probability.ParameterEstimation

/-! Actual construction of the UNCHANGED ComponentCertificates. The confidence
Holevo bound is the prescribed parameter-selection condition; spectra, thermal
losses, measurable selection, disturbance and domination are proved here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter
namespace CVQKD.Integration
open CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly
open CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Resolution CVQKD.Operator ContinuousLinearMap

/-- Zero witness outside the literal physical confidence region; the
original full continuous records remain present inside it. -/
def confidenceSelectedWitness (n : ℕ) (t u : ℝ) (lo hi : Fin 4 → ℝ)
    (Λ : ParameterMatrix) (z : Records n) : HermitianTC (CanonicalCopy n) :=
  if componentParameters Λ ∈ confidenceSet n u lo hi then
    totalClippingWitness n (gramAcceptance n lo hi) Λ
      (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t) z
  else 0

/-- No component-certificate, spectrum, filter-loss or classical-transport
premise occurs in this constructor. chiBar is required to bound the literal
covariance scalar over the chosen physical confidence region. -/
def actualComponentCertificates (n : ℕ) (hn : 4 ≤ n) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (t u chiBar : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2) (lo hi : Fin 4 → ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u lo hi → componentCovarianceHolevoBits Λ ≤ chiBar) :
    ComponentCertificates n η (gramAcceptance n lo hi)
      (certificateError t u) (certificateExponent n chiBar t) := by
  have hn0 : 0 < n := by omega
  have hA := measurableSet_gramAcceptance n lo hi
  have ha := (actual_thresholds_measurable n t).1
  have hb := (actual_thresholds_measurable n t).2
  have hp := ae_parameter_posDef n hη1
  have ha0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < actualLowerThreshold n Λ t :=
    Eventually.of_forall fun _ => Real.exp_pos _
  have hb0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < actualUpperThreshold n Λ t :=
    Eventually.of_forall fun _ => Real.exp_pos _
  have ha1 : ∀ᵐ Λ ∂normalizedMeasure n η, actualLowerThreshold n Λ t ≤ 1 :=
    hp.mono fun Λ hΛ => actualLowerThreshold_le_one n Λ hΛ ht
  have hE : ∀ᵐ Λ ∂normalizedMeasure n η, filterLoss
      (cfc (fun x : ℝ => Real.sqrt (min 1 (x / actualLowerThreshold n Λ t)))
        (operator (eveMarginal n Λ))) (eveMarginal n Λ) ≤ Real.exp (-t) :=
    hp.mono fun Λ hΛ => actual_eve_lower_filterLoss_le n hn0 Λ hΛ ht
  have hc : ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss
        (cfc (fun x : ℝ => Real.sqrt (actualUpperThreshold n Λ t /
          max (actualUpperThreshold n Λ t) x)) (operator (bobConditional n Λ y)))
        (bobConditional n Λ y)) ≤ Real.exp (-t) :=
    hp.mono fun Λ hΛ => actual_weighted_conditional_loss_le n hn0 Λ hΛ ht
  obtain ⟨hwi,hwp,hwfi,hwm,hrm,hrn,_heri,hbounds⟩ :=
    actualContinuousClipping_family n hn hη0 hη1 hA ha hb ha0 ha1 hb0 hE hc
  have hS := measurableSet_component_mem_confidence n u lo hi
  refine {
    witness := confidenceSelectedWitness n t u lo hi
    reference := fun Λ => totalClippingReference n Λ
      (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t)
    width := bobVariance
    witness_integrable := ?_
    witness_positive := ?_
    witness_mass := ?_
    reference_measurable := hrm
    reference_positive := Eventually.of_forall fun Λ => (hrn Λ).1
    reference_trace := Eventually.of_forall fun Λ => (hrn Λ).2
    width_measurable := actual_covariance_measurable.2.1
    width_positive := hp.mono fun Λ hΛ => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
    component_error := ?_
    component_domination := ?_
  }
  · change Integrable (Set.indicator
      {p : ParameterMatrix × Records n | componentParameters p.1 ∈ confidenceSet n u lo hi}
      (fun p => totalClippingWitness n (gramAcceptance n lo hi) p.1
        (actualLowerThreshold n p.1 t) (actualUpperThreshold n p.1 t) p.2)) _
    exact hwi.indicator (hS.preimage measurable_fst)
  · apply Eventually.of_forall
    intro p
    unfold confidenceSelectedWitness
    split_ifs
    · exact hwp p.1 p.2
    · exact positive_zero
  · apply Eventually.of_forall
    intro Λ
    by_cases hconf : componentParameters Λ ∈ confidenceSet n u lo hi
    · simpa only [confidenceSelectedWitness, if_pos hconf] using hwm Λ
    · simp only [confidenceSelectedWitness, if_neg hconf, map_zero, integral_zero]
      norm_num
  · filter_upwards [hp] with Λ hΛ
    by_cases hconf : componentParameters Λ ∈ confidenceSet n u lo hi
    · have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t) :=
        ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
      have he := actualContinuousClipping_exp_error n hn0 hA Λ hv t
        (actual_eve_lower_filterLoss_le n hn0 Λ hΛ ht)
        (actual_weighted_conditional_loss_le n hn0 Λ hΛ ht)
      simp only [confidenceSelectedWitness, if_pos hconf]
      unfold certificateError
      exact he.trans (le_add_of_nonneg_right (by positivity))
    · have he := actual_accepted_component_trace_bound n hu hun lo hi Λ hΛ hconf
      have hnrm (z : Records n) : ‖componentDensity n (gramAcceptance n lo hi) Λ z‖ =
          realTrace (componentDensity n (gramAcceptance n lo hi) Λ z) :=
        (componentDensity_positive n (gramAcceptance n lo hi) Λ z).traceNorm_eq
      simp only [confidenceSelectedWitness, if_neg hconf, sub_zero, hnrm]
      unfold certificateError
      exact he.trans (le_add_of_nonneg_left (by positivity))
  · filter_upwards [hp,hbounds] with Λ hΛ hbound
    apply Eventually.of_forall
    intro y
    have hwidth := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
    have hg := gaussianDensity_nonneg n hwidth y
    have href : 0 ≤ operator (totalClippingReference n Λ
        (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t)) :=
      (nonneg_iff_isPositive _).mpr (hrn Λ).1
    by_cases hconf : componentParameters Λ ∈ confidenceSet n u lo hi
    · simp only [confidenceSelectedWitness, if_pos hconf]
      exact (hbound.2 y).trans (smul_le_smul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (actual_threshold_ratio_le n Λ hΛ chiBar t
          (hchi Λ hΛ hconf)) hg) href)
    · simp only [confidenceSelectedWitness, if_neg hconf, densityIntegral_zero, map_zero]
      exact smul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hg) href

end CVQKD.Integration

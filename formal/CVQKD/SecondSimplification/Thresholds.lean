import CVQKD.Integration.ThresholdFields
import CVQKD.Amplitude.Comparison

/-! New names for the actual one-factor conditional threshold, exponent and
disjoint-branch error.  All v0.11 quantities remain unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter
namespace CVQKD.SecondSimplification
open CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly
  CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Integration CVQKD.Amplitude CVQKD.Operator

def conditionalThreshold (n : ℕ) (Λ : ParameterMatrix) (t : ℝ) : ℝ :=
  Real.exp (-n * thermalEntropy (conditionalRatio Λ) + Real.sqrt (2*n*t))

def exponent (n : ℕ) (chiBar t : ℝ) : ℝ :=
  n * chiBar + ((2 + Real.sqrt 2) * Real.sqrt (n*t) + t) / Real.log 2

def componentError (t u : ℝ) : ℝ := max (2 * Real.exp (-t)) (12 * Real.exp (-u))

section ThresholdBoundary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The upper filter is exactly the identity when beta is at least one on
a normalized positive state.  This covers the large-threshold boundary. -/
theorem upperClipFilter_eq_one {β : ℝ} (hβ : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    upperClipFilter β ρ = 1 := by
  have hb : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hband := positiveContraction_spectrum (normalized_operator_mem_Icc hρ ht).1
    (normalized_operator_mem_Icc hρ ht).2
  change cfc (upperClipScalar β) (operator ρ) = 1
  calc
    _ = cfc (fun _ : ℝ => 1) (operator ρ) :=
      cfc_congr fun x hx => upperClipScalar_eq_one hb ((hband hx).2.trans hβ)
    _ = 1 := cfc_const_one (R := ℝ) (operator ρ) hρ.isSelfAdjoint

theorem upper_filterLoss_zero {β : ℝ} (hβ : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    filterLoss (upperClipFilter β ρ) ρ = 0 := by
  rw [upperClipFilter_eq_one hβ hρ ht]
  have hid : sandwichMap (1 : H →L[ℂ] H) ρ = ρ := by
    apply operator_injective
    change (1 : H →L[ℂ] H) ∘L operator ρ ∘L (1 : H →L[ℂ] H).adjoint = operator ρ
    rw [ContinuousLinearMap.adjoint_one]
    rfl
  rw [filterLoss, hid, sub_self]

end ThresholdBoundary

theorem conditionalThreshold_ge_one_of_pure (n : ℕ) (Λ : ParameterMatrix) (t : ℝ)
    (hpure : conditionalRatio Λ = 0) : 1 ≤ conditionalThreshold n Λ t := by
  apply Real.one_le_exp_iff.mpr
  simpa [hpure, thermalEntropy] using Real.sqrt_nonneg (2 * (n : ℝ) * t)

/-- Direct specialization to Fin n, with exactly one thermal factor per
copy.  The scalar theorem includes pure factors and zero spectral weights. -/
theorem conditional_large_weight_sum (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∑' k, if conditionalThreshold n Λ t < finiteConditionalWeight n Λ k
      then finiteConditionalWeight n Λ k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r : Fin n → ℝ := fun _ => conditionalRatio Λ
  have h := thermal_large_weight_sum r (fun _ => conditionalRatio_nonneg Λ hΛ)
    (fun _ => conditionalRatio_lt_one Λ hΛ) ht
  have he : thermalProductEntropy r = n * thermalEntropy (conditionalRatio Λ) := by
    simp [thermalProductEntropy, r]
  rw [he, Fintype.card_fin] at h
  simpa only [conditionalThreshold, neg_mul, r, thermalRawProductWeight, finiteConditionalWeight] using h

/-- Actual conditional CFC loss, at the one-factor threshold, for every
unaccepted Bob record and every admissible parameter. -/
theorem conditional_filterLoss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    {t : ℝ} (ht : 0 < t) :
    filterLoss (upperClipFilter (conditionalThreshold n Λ t) (bobConditional n Λ y))
      (bobConditional n Λ y) ≤ Real.exp (-t) := by
  by_cases hb : 1 ≤ conditionalThreshold n Λ t
  · rw [upper_filterLoss_zero hb (bobConditional_positive n hn Λ hΛ y)
      (bobConditional_trace n hn Λ hΛ y)]
    exact (Real.exp_pos _).le
  have hs := thermalRawProduct_event_summable (fun _ : Fin n => conditionalRatio Λ)
    (fun _ => conditionalRatio_nonneg Λ hΛ) (fun _ => conditionalRatio_lt_one Λ hΛ)
    (fun w => conditionalThreshold n Λ t < w)
  exact (upper_filterLoss_le_tail (bobConditional_positive n hn Λ hΛ y)
    (finiteConditionalWeight n Λ) (finiteConditionalWeight_nonneg n Λ hΛ)
    (bobConditional_clippingLosses n hn Λ hΛ y) (Real.exp_pos _) hs).trans
      (conditional_large_weight_sum n hn Λ hΛ ht)

theorem conditionalThreshold_measurable (n : ℕ) (t : ℝ) :
    Measurable (fun Λ => conditionalThreshold n Λ t) := by
  have hSc := measurable_thermalEntropy.comp actual_ratios_measurable.2.2
  unfold conditionalThreshold
  fun_prop

/-- Weighted integrability precedes the scalar integration bound.  In
particular no normalized conditional state is integrated against bare volume. -/
theorem weighted_conditional_loss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∫ y, gaussianDensity n (bobVariance Λ) y *
      filterLoss (upperClipFilter (conditionalThreshold n Λ t) (bobConditional n Λ y))
        (bobConditional n Λ y)) ≤ Real.exp (-t) := by
  have hb : 0 < conditionalThreshold n Λ t := Real.exp_pos _
  have hs : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hG : AEStronglyMeasurable (fun y => upperClipFilter (conditionalThreshold n Λ t)
      (bobConditional n Λ y)) volume :=
    clipping_G_measurable aestronglyMeasurable_const
      (bobConditional_aestronglyMeasurable n hn Λ hΛ) (Eventually.of_forall fun _ => hb)
      (Eventually.of_forall (bobConditional_positive n hn Λ hΛ))
      (Eventually.of_forall (bobConditional_trace n hn Λ hΛ))
  have hGn (y : Outcome n) : ‖upperClipFilter (conditionalThreshold n Λ t)
      (bobConditional n Λ y)‖ ≤ 1 :=
    positiveContraction_norm_le _ (clipping_G_contraction hb _).1 (clipping_G_contraction hb _).2
  have hi := weightedConditionalLoss_integrable n hn Λ hΛ hG hGn
  calc
    _ ≤ ∫ y, gaussianDensity n (bobVariance Λ) y * Real.exp (-t) := by
      apply integral_mono hi ((integrable_gaussianDensity n hs).mul_const _)
      intro y
      exact mul_le_mul_of_nonneg_left (conditional_filterLoss_le n hn Λ hΛ y ht)
        (gaussianDensity_nonneg n hs y)
    _ = Real.exp (-t) := by rw [integral_mul_const, integral_gaussianDensity n hs, one_mul]

/-- Exact threshold ratio, retaining the actual optical entropy identity. -/
theorem threshold_ratio_eq (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (t : ℝ) :
    conditionalThreshold n Λ t / actualLowerThreshold n Λ t =
      (2 : ℝ) ^ exponent n (componentCovarianceHolevoBits Λ) t := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd := component_thermalEntropy_difference_schur Λ hΛ
  have hS : (∑ j, thermalEntropy (actualThermalRatios Λ j)) -
      thermalEntropy (conditionalRatio Λ) = componentCovarianceHolevoBits Λ * Real.log 2 := by
    apply (div_eq_iff hln.ne').mp
    simpa only [Fin.sum_univ_two, actualThermalRatios, Matrix.cons_val_zero,
      Matrix.cons_val_one, unconditionalFirstRatio, unconditionalSecondRatio, conditionalRatio] using hd
  rw [conditionalThreshold, actualLowerThreshold, ← Real.exp_sub,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : Real.log 2 * exponent n (componentCovarianceHolevoBits Λ) t =
      n * componentCovarianceHolevoBits Λ * Real.log 2 +
        (2 + Real.sqrt 2) * Real.sqrt (n*t) + t := by
    unfold exponent
    field_simp
    ring
  rw [he, show 2 * (n : ℝ) * t = 2 * (n*t) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  nlinarith

theorem threshold_ratio_le (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (chiBar t : ℝ)
    (hchi : componentCovarianceHolevoBits Λ ≤ chiBar) :
    conditionalThreshold n Λ t / actualLowerThreshold n Λ t ≤ (2 : ℝ) ^ exponent n chiBar t := by
  rw [threshold_ratio_eq n Λ hΛ t]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold exponent
  linarith [mul_le_mul_of_nonneg_left hchi (Nat.cast_nonneg (α := ℝ) n)]

theorem componentError_nonneg (t u : ℝ) : 0 ≤ componentError t u := by
  unfold componentError
  positivity

theorem componentError_le_amplitudeError (t u : ℝ) :
    componentError t u ≤ amplitudeError t u := by
  unfold componentError amplitudeError
  apply max_le <;> nlinarith [Real.exp_pos (-t), Real.exp_pos (-u)]

theorem exponent_le_certificateExponent (n : ℕ) (chiBar t : ℝ) :
    exponent n chiBar t ≤ certificateExponent n chiBar t := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hm := mul_le_mul_of_nonneg_right (show 2 + Real.sqrt 2 ≤ 4 by linarith)
    (Real.sqrt_nonneg ((n : ℝ)*t))
  unfold exponent certificateExponent
  have hd := div_le_div_of_nonneg_right (show (2 + Real.sqrt 2) * Real.sqrt ((n : ℝ)*t) + t ≤
    4 * Real.sqrt ((n : ℝ)*t) + t by linarith) hlog.le
  linarith

theorem resourceError_le_amplitude (n cutoff : ℕ) (η R t u : ℝ)
    (hc : 0 ≤ deFinettiCoefficient n cutoff η) :
    amplitudeResourceError n cutoff η R (componentError t u) ≤
      amplitudeResourceError n cutoff η R (amplitudeError t u) := by
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (componentError_le_amplitudeError t u) hc)
  unfold amplitudeResourceError
  linarith

theorem totalError_le_amplitude (n cutoff r : ℕ) (η R t u εPA : ℝ)
    (hc : 0 ≤ deFinettiCoefficient n cutoff η) :
    amplitudeResourceError n cutoff η R (componentError t u) +
      (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 ≤
    amplitudeResourceError n cutoff η R (amplitudeError t u) +
      (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  linarith [resourceError_le_amplitude n cutoff η R t u hc]

theorem keyBudget_ge_amplitude (n m r : ℕ) (chiBar c εPA t : ℝ) :
    realKeyBudget n m r chiBar c εPA t ≤
      2 * (n : ℝ) - exponent n chiBar t - Real.logb 2 c -
        (m : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / εPA) := by
  have h := exponent_le_certificateExponent n chiBar t
  unfold realKeyBudget
  linarith

end CVQKD.SecondSimplification

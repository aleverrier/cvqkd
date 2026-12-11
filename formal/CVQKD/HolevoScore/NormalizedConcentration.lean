import CVQKD.HolevoScore.Normalized
import CVQKD.HolevoScore.Certificate
import Mathlib.Probability.Moments.MGFAnalytic

/-! Actual optical-law means and concentration for the v0.35 residual statistic.
All probabilistic statements use the original unconditioned record law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Topology
open MeasureTheory ProbabilityTheory Filter
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability CVQKD.Components CVQKD.VirtualSymmetry
  CVQKD.Heterodyne CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- An exact Gamma MGF on a neighbourhood of zero yields its actual first moment. -/
theorem integrable_and_integral_of_gamma_mgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (n : ℕ)
    (hi : ∀ θ : ℝ, θ < 1 → Integrable (fun z => Real.exp (θ*X z)) μ)
    (hm : ∀ θ : ℝ, θ < 1 → mgf X μ θ = ((1-θ)⁻¹)^n) :
    Integrable X μ ∧ (∫ z, X z ∂μ) = (n : ℝ) := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 by norm_num))
    intro θ hθ
    exact hi θ hθ
  refine ⟨integrable_of_mem_interior_integrableExpSet hmem,?_⟩
  have hd : HasDerivAt (fun θ : ℝ => ((1-θ)⁻¹)^n) (n : ℝ) 0 := by
    convert! ((((hasDerivAt_id (0 : ℝ)).const_sub 1).inv (by norm_num)).pow n) using 1
    first | rfl | norm_num
  have he : mgf X μ =ᶠ[𝓝 (0 : ℝ)] (fun θ : ℝ => ((1-θ)⁻¹)^n) := by
    filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    exact hm θ hθ
  rw [← deriv_mgf_zero hmem]
  exact (hd.congr_of_eventuallyEq he).deriv

theorem integral_standardizedLinear (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) (b : ℂ) :
    Integrable (standardizedLinear n Λ b) (actualRecordLaw n Λ) ∧
      (∫ z, standardizedLinear n Λ b z ∂actualRecordLaw n Λ) = (n : ℝ) :=
  integrable_and_integral_of_gamma_mgf _ _ n
    (fun θ hθ => integrable_exp_standardizedLinear n hn Λ hΛ b θ hθ)
    (fun θ hθ => mgf_standardizedLinear n hn Λ hΛ b θ hθ)

theorem integral_standardizedSix (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) (j : Fin 6) :
    Integrable (standardizedSixEnergy n Λ j) (actualRecordLaw n Λ) ∧
      (∫ z, standardizedSixEnergy n Λ j z ∂actualRecordLaw n Λ) = (n : ℝ) :=
  integrable_and_integral_of_gamma_mgf _ _ n
    (fun θ hθ => integrable_exp_standardizedSix n hn Λ hΛ j θ hθ)
    (fun θ hθ => mgf_standardizedSix n hn Λ hΛ j θ hθ)

/-- The scalar covariance expression is the actual unconditioned score expectation. -/
theorem Score.actual_mean (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) :
    Integrable (fun z => M.value (empiricalGram n z)) (actualRecordLaw n Λ) ∧
      (∫ z, M.value (empiricalGram n z) ∂actualRecordLaw n Λ) =
        M.value (componentParameters Λ) := by
  obtain ⟨hiL,hmL⟩ := integral_standardizedLinear n hn Λ hΛ M.factor
  obtain ⟨hiB,hmB⟩ := integral_standardizedSix n hn Λ hΛ 1
  have hμ := M.mean_pos hM hne Λ hΛ
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let a := M.mA*gaussianLinearVariance Λ M.factor / M.value (componentParameters Λ)
  let b := M.residue*bobVariance Λ / M.value (componentParameters Λ)
  have hab : a+b=1 := by
    dsimp [a,b]
    rw [← add_div,← M.mean_factorization hM,div_self hμ.ne']
  have hstd : M.standardized n Λ = fun z =>
      a*standardizedLinear n Λ M.factor z+b*standardizedSixEnergy n Λ 1 z :=
    M.standardized_factorization hM n hn Λ hΛ
  have hi : Integrable (M.standardized n Λ) (actualRecordLaw n Λ) := by
    rw [hstd]
    exact (hiL.const_mul a).add (hiB.const_mul b)
  have hm : (∫ z, M.standardized n Λ z ∂actualRecordLaw n Λ) = (n : ℝ) := by
    rw [hstd,integral_add (hiL.const_mul a) (hiB.const_mul b),integral_const_mul,
      integral_const_mul,hmL,hmB,← add_mul,hab,one_mul]
  have he : (fun z => M.value (empiricalGram n z)) =
      fun z => (M.value (componentParameters Λ)/(n : ℝ))*M.standardized n Λ z := by
    funext z
    dsimp [Score.standardized]
    field_simp
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hm,div_mul_cancel₀ _ hn0]

/-- The manuscript residual formula has the claimed actual Gaussian mean. -/
theorem residual_actual_mean (a : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) :
    Integrable (fun z : Records n => residualStatistic n a δ z.1 z.2)
      (actualRecordLaw n Λ) ∧
    (∫ z, residualStatistic n a δ z.1 z.2 ∂actualRecordLaw n Λ) =
      residualMean a δ (componentParameters Λ) := by
  have hne : 0 < (residualScore a δ).mA+(residualScore a δ).mB := by
    dsimp [residualScore]
    positivity
  have h := (residualScore a δ).actual_mean (residualScore_psd a hδ) hne n hn Λ hΛ
  simp_rw [empiricalGram_eq_reconciliation,residualScore_empirical,residualScore_value] at h
  exact h

/-- Exact lower tail for the literal residual statistic. -/
theorem residual_actual_lower_tail (a : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) {u : ℝ} (hu : 0 < u) :
    (actualRecordLaw n Λ).real {z | residualStatistic n a δ z.1 z.2 <
      residualMean a δ (componentParameters Λ)*kappaMinus n u} ≤ Real.exp (-u) := by
  have hne : 0 < (residualScore a δ).mA+(residualScore a δ).mB := by
    dsimp [residualScore]
    positivity
  have h := (residualScore a δ).actual_lower_tail (residualScore_psd a hδ) hne n hn Λ hΛ hu
  simp_rw [empiricalGram_eq_reconciliation,residualScore_empirical,residualScore_value] at h
  exact h

/-- Exact upper tail, prior to decoding or acceptance conditioning. -/
theorem residual_actual_upper_tail (a : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) {v : ℝ} (hv : 0 < v) :
    (actualRecordLaw n Λ).real {z | residualMean a δ (componentParameters Λ)*kappaPlus n v <
      residualStatistic n a δ z.1 z.2} ≤ Real.exp (-v) := by
  have hne : 0 < (residualScore a δ).mA+(residualScore a δ).mB := by
    dsimp [residualScore]
    positivity
  have h := (residualScore a δ).actual_upper_tail (residualScore_psd a hδ) hne n hn Λ hΛ hv
  simp_rw [empiricalGram_eq_reconciliation,residualScore_empirical,residualScore_value] at h
  exact h

/-- Exact intended-channel covariance formula, with a possibly mismatched prediction. -/
theorem residualMean_channel (a b : ℂ) (δ sA noise : ℝ) :
    residualMean a δ ![sA,noise+‖b‖^2*sA,b.re*sA,b.im*sA] =
      noise+(δ+‖a-b‖^2)*sA := by
  simp only [residualMean,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

/-- The matched predictor leaves exactly the noise and the energy penalty. -/
theorem residualMean_matched_channel (a : ℂ) (δ sA noise : ℝ) :
    residualMean a δ ![sA,noise+‖a‖^2*sA,a.re*sA,a.im*sA] = noise+δ*sA := by
  simpa using residualMean_channel a a δ sA noise

/-- The Gaussian channel formula in the main text, with the physical variance relation explicit. -/
theorem residual_actual_channel_mean (a b : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) (sA noise : ℝ)
    (hchannel : componentParameters Λ = ![sA,noise+‖b‖^2*sA,b.re*sA,b.im*sA]) :
    (∫ z, residualStatistic n a δ z.1 z.2 ∂actualRecordLaw n Λ) =
      noise+(δ+‖a-b‖^2)*sA := by
  rw [(residual_actual_mean a hδ n hn Λ hΛ).2,hchannel,residualMean_channel]

/-- Positive division changes neither strict lower-tail event nor its boundary. -/
theorem Score.rescale_lower_event (M : Score) {k : ℝ} (hk : 0 < k)
    (n : ℕ) (g : Fin 4 → ℝ) (κ : ℝ) :
    {z : Records n | (M.rescale k).value (empiricalGram n z) < (M.rescale k).value g*κ} =
      {z : Records n | M.value (empiricalGram n z) < M.value g*κ} := by
  ext z
  simp only [Set.mem_ofPred_eq,M.rescale_value,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hk]

/-- The upper-tail event has the same exact positive-scale invariance. -/
theorem Score.rescale_upper_event (M : Score) {k : ℝ} (hk : 0 < k)
    (n : ℕ) (g : Fin 4 → ℝ) (κ : ℝ) :
    {z : Records n | (M.rescale k).value g*κ < (M.rescale k).value (empiricalGram n z)} =
      {z : Records n | M.value g*κ < M.value (empiricalGram n z)} := by
  ext z
  simp only [Set.mem_ofPred_eq,M.rescale_value,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hk]

end CVQKD.HolevoScore

import CVQKD.Batched.Theorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative analytic consequences of the actual v0.35 frame coefficient.
The polynomial prefactor and logarithmic component-error decay are proved.
The eventual bound on the actual beta frame error is an explicit assumption;
no cutoff-ratio or complete secret-rate convergence theorem is asserted here. -/
noncomputable section
open scoped Topology
open Filter
namespace CVQKD.V035
open CVQKD.Operator CVQKD.VirtualSymmetry

/-- The explicit n-independent coefficient for the degree-four frame bound. -/
def framePolynomialConstant (η : ℝ) : ℝ := (η / (1-η))^4 / 6

theorem framePolynomialConstant_nonneg (η : ℝ) : 0 ≤ framePolynomialConstant η := by
  unfold framePolynomialConstant
  positivity

/-- An exact logarithmic analysis parameter is sublinear. -/
theorem logarithmic_parameter_div_tendsto_zero (c : ℝ) :
    Tendsto (fun n : ℕ => (c*Real.log (n : ℝ))/(n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  simpa [mul_div_assoc] using h.const_mul c

/-- The exact logarithmic choice satisfies the theorem's strict u domain
for all sufficiently large block lengths. A lower bound alone does not imply it. -/
theorem logarithmic_parameter_eventually_admissible (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < c*Real.log (n : ℝ) ∧ c*Real.log (n : ℝ) < (n : ℝ)/2 := by
  have h := logarithmic_parameter_div_tendsto_zero c
  have hb := (tendsto_order.1 h).2 (1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop 2,hb] with n hn hlt
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  refine ⟨mul_pos hc (Real.log_pos hn1),?_⟩
  have he := (div_lt_iff₀ (lt_trans zero_lt_one hn1)).mp hlt
  linarith

/-- The actual mass has at most fourth-degree growth, with an explicit constant. -/
theorem normalizingMass_polynomial_bound (n : ℕ) (hn : 4 ≤ n) (η : ℝ) :
    normalizingMass n η ≤ framePolynomialConstant η * (n : ℝ)^4 / 2 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ (n : ℝ)-1 := by linarith
  have h2 : 0 ≤ (n : ℝ)-2 := by linarith
  have h3 : 0 ≤ (n : ℝ)-3 := by linarith
  have h2sq : ((n : ℝ)-2)^2 ≤ (n : ℝ)^2 := by nlinarith
  have hab := mul_le_mul (show (n : ℝ)-1 ≤ n by linarith) h2sq
    (sq_nonneg ((n : ℝ)-2)) (Nat.cast_nonneg n)
  have habc := mul_le_mul hab (show (n : ℝ)-3 ≤ n by linarith) h3
    (by positivity : 0 ≤ (n : ℝ)*(n : ℝ)^2)
  have ha : CVQKD.Gaussian.aN n ≤ (n : ℝ)^4 := by
    unfold CVQKD.Gaussian.aN
    nlinarith only [habc]
  have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 12))
    (by positivity : 0 ≤ (η/(1-η))^4)
  unfold normalizingMass framePolynomialConstant
  nlinarith only [h]

/-- Once the actual frame defect is at most one half, the actual coefficient
is bounded by the displayed degree-four polynomial, uniformly in the cutoff. -/
theorem deFinettiCoefficient_polynomial_bound (n cutoff : ℕ) (hn : 4 ≤ n) (η : ℝ)
    (herr : errorBound n cutoff η ≤ 1/2) :
    deFinettiCoefficient n cutoff η ≤ framePolynomialConstant η * (n : ℝ)^4 := by
  have hden : 0 < 1-errorBound n cutoff η := by linarith
  apply (div_le_iff₀ hden).mpr
  have hm := normalizingMass_polynomial_bound n hn η
  have hC : 0 ≤ framePolynomialConstant η * (n : ℝ)^4 :=
    mul_nonneg (framePolynomialConstant_nonneg η) (by positivity)
  have h := mul_le_mul_of_nonneg_left
    (show (1/2 : ℝ) ≤ 1-errorBound n cutoff η by linarith) hC
  linarith

/-- Literal degree-four big-O growth of the actual reduction coefficient,
conditional only on eventual control of its actual frame-error denominator. -/
theorem deFinettiCoefficient_isBigO (cutoff : ℕ → ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (herr : ∀ᶠ n in atTop, errorBound n (cutoff n) η ≤ 1/2) :
    Asymptotics.IsBigO atTop (fun n : ℕ => deFinettiCoefficient n (cutoff n) η)
      (fun n : ℕ => (n : ℝ)^4) := by
  apply Asymptotics.IsBigO.of_bound (framePolynomialConstant η)
  filter_upwards [eventually_ge_atTop 4,herr] with n hn he
  have hc : 0 ≤ deFinettiCoefficient n (cutoff n) η := by
    apply div_nonneg (normalizingMass_pos n hn hη0 hη1).le
    linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ)^4 by positivity)] using
      deFinettiCoefficient_polynomial_bound n (cutoff n) hn η he

/-- The beta-integral definition makes the actual frame defect nonnegative. -/
theorem actualFrameError_nonneg (n cutoff : ℕ) (hn : 4 ≤ n)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 ≤ errorBound n cutoff η := by
  unfold errorBound
  rw [← CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta hn]
  exact mul_nonneg (CVQKD.Gaussian.Bnk_nonneg hn cutoff)
    (CVQKD.Gaussian.betaSurvival_nonneg hn cutoff hη0 hη1)

/-- A fixed strictly positive lower bound on the actual frame coefficient.
No rank theorem or assumed nonzero reference mass is used. -/
theorem deFinettiCoefficient_lower (n cutoff : ℕ) (hn : 4 ≤ n)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n cutoff η < 1) :
    (η/(1-η))^4 ≤ deFinettiCoefficient n cutoff η := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (4 : ℝ) ≤ ((n : ℝ)-2)^2 := by nlinarith
  have hab := mul_le_mul (show (3 : ℝ) ≤ (n : ℝ)-1 by linarith) h2
    (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ (n : ℝ)-1)
  have habc := mul_le_mul hab (show (1 : ℝ) ≤ (n : ℝ)-3 by linarith)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 ≤ ((n : ℝ)-1)*((n : ℝ)-2)^2)
  have ha : (12 : ℝ) ≤ CVQKD.Gaussian.aN n := by
    norm_num [CVQKD.Gaussian.aN] at habc ⊢
    exact habc
  have hmass : (η/(1-η))^4 ≤ normalizingMass n η := by
    have h := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 12))
      (by positivity : 0 ≤ (η/(1-η))^4)
    simpa only [div_self (by norm_num : (12 : ℝ) ≠ 0), one_mul, normalizingMass] using h
  apply hmass.trans
  apply (le_div_iff₀ (sub_pos.mpr herr)).mpr
  have hm := (normalizingMass_pos n hn hη0 hη1).le
  have he := actualFrameError_nonneg n cutoff hn η hη0.le hη1.le
  nlinarith [mul_nonneg hm he]

/-- The exact base-two de Finetti penalty per signal vanishes under eventual
control of the actual frame defect. Both positive and negative logarithms
are bounded; no unproved assumption cDF >= 1 is inserted. -/
theorem log_deFinettiCoefficient_div_tendsto_zero (cutoff : ℕ → ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (herr : ∀ᶠ n in atTop, errorBound n (cutoff n) η ≤ 1/2) :
    Tendsto (fun n : ℕ => Real.logb 2 (deFinettiCoefficient n (cutoff n) η)/(n : ℝ))
      atTop (𝓝 0) := by
  let a : ℝ := (η/(1-η))^4
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < framePolynomialConstant η := by unfold framePolynomialConstant; positivity
  have hlo : Tendsto (fun n : ℕ => Real.log a/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun n : ℕ =>
      (Real.log (framePolynomialConstant η)+4*Real.log (n : ℝ))/(n : ℝ))
      atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ => Real.log (framePolynomialConstant η)/(n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_div, zero_add] using hc.add (logarithmic_parameter_div_tendsto_zero 4)
  have hlog : Tendsto (fun n : ℕ => Real.log (deFinettiCoefficient n (cutoff n) η)/(n : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [eventually_ge_atTop 4,herr] with n hn he
      exact div_le_div_of_nonneg_right (Real.log_le_log ha
        (deFinettiCoefficient_lower n (cutoff n) hn η hη0 hη1 (by linarith))) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 4,herr] with n hn he
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hc : 0 < deFinettiCoefficient n (cutoff n) η :=
        ha.trans_le (deFinettiCoefficient_lower n (cutoff n) hn η hη0 hη1 (by linarith))
      have hb := Real.log_le_log hc (deFinettiCoefficient_polynomial_bound n (cutoff n) hn η he)
      rw [Real.log_mul hC.ne' (pow_pos hn0 4).ne', Real.log_pow] at hb
      exact div_le_div_of_nonneg_right hb hn0.le
  have h := hlog.div_const (Real.log 2)
  simpa only [Real.logb, div_div, mul_comm, zero_div] using h

/-- Dividing the literal thermal square root by n exactly yields the square
root of t/n. This identity holds even before imposing an asymptotic schedule. -/
theorem sqrt_thermal_div (n : ℕ) (hn : 0 < n) (t : ℝ) :
    Real.sqrt ((n : ℝ)*t)/(n : ℝ) = Real.sqrt (t/(n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have he : t/(n : ℝ) = ((n : ℝ)*t)/(n : ℝ)^2 := by field_simp
  rw [he, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]

/-- The exact finite-size penalty per signal vanishes for every sublinear
thermal parameter, once the actual frame defect is eventually controlled. -/
theorem deltaFin_div_tendsto_zero_of_sublinear (cutoff : ℕ → ℕ) (t : ℕ → ℝ)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : ∀ᶠ n in atTop, errorBound n (cutoff n) η ≤ 1/2)
    (ht : Tendsto (fun n : ℕ => t n/(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => CVQKD.Batched.deltaFin n (cutoff n) η (t n)/(n : ℝ))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (t n/(n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have h := (((hs.const_mul (2+Real.sqrt 2)).add ht).div_const (Real.log 2)).add
    (log_deFinettiCoefficient_div_tendsto_zero cutoff η hη0 hη1 herr)
  simp only [mul_zero,add_zero,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [CVQKD.Batched.deltaFin, add_div]
  rw [← sqrt_thermal_div n hn (t n)]
  ring

/-- In particular, exact logarithmic thermal parameters have vanishing
literal Delta_fin/n. The cutoff-tail condition remains explicit. -/
theorem deltaFin_logarithmic_div_tendsto_zero (cutoff : ℕ → ℕ) (c η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (herr : ∀ᶠ n in atTop, errorBound n (cutoff n) η ≤ 1/2) :
    Tendsto (fun n : ℕ => CVQKD.Batched.deltaFin n (cutoff n) η
      (c*Real.log (n : ℝ))/(n : ℝ)) atTop (𝓝 0) :=
  deltaFin_div_tendsto_zero_of_sublinear cutoff _ η hη0 hη1 herr
    (logarithmic_parameter_div_tendsto_zero c)

/-- Logarithmic analysis parameters yield an explicit negative-power bound
on the actual component error, including its factor two. -/
theorem component_error_polynomial_bound (n cutoff : ℕ) (hn : 4 ≤ n)
    (η δ t u : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η ≤ 1/2)
    (ht : (4+δ)*Real.log n ≤ t) (hu : (4+δ)*Real.log n ≤ u) :
    deFinettiCoefficient n cutoff η * max (2*Real.exp (-t)) (Real.exp (-u)) ≤
      2*framePolynomialConstant η * (n : ℝ)^(-δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcoef : 0 ≤ deFinettiCoefficient n cutoff η := by
    apply div_nonneg (normalizingMass_pos n hn hη0 hη1).le
    linarith
  have he : Real.exp (-((4+δ)*Real.log n)) = (n : ℝ)^(-(4+δ)) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    ring
  have het : Real.exp (-t) ≤ (n : ℝ)^(-(4+δ)) := by
    rw [← he]
    exact Real.exp_le_exp.mpr (neg_le_neg ht)
  have heu : Real.exp (-u) ≤ (n : ℝ)^(-(4+δ)) := by
    rw [← he]
    exact Real.exp_le_exp.mpr (neg_le_neg hu)
  have hm : max (2*Real.exp (-t)) (Real.exp (-u)) ≤ 2*(n : ℝ)^(-(4+δ)) := by
    apply max_le
    · exact mul_le_mul_of_nonneg_left het (by norm_num)
    · linarith [Real.rpow_nonneg hn0.le (-(4+δ))]
  have hp : (n : ℝ)^4 * (n : ℝ)^(-(4+δ)) = (n : ℝ)^(-δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
    congr 1
    norm_num
  calc
    _ ≤ (framePolynomialConstant η * (n : ℝ)^4) * (2*(n : ℝ)^(-(4+δ))) :=
      mul_le_mul (deFinettiCoefficient_polynomial_bound n cutoff hn η herr) hm
        (le_max_of_le_left (by positivity))
        (mul_nonneg (framePolynomialConstant_nonneg η) (by positivity))
    _ = 2*framePolynomialConstant η * ((n : ℝ)^4 * (n : ℝ)^(-(4+δ))) := by ring
    _ = _ := by rw [hp]

/-- Along any cutoff sequence with eventual actual frame error at most one
half, logarithmic t,u make the actual amplified component error vanish.
The derivation of that eventual frame-error premise is separate. -/
theorem component_error_tendsto_zero (cutoff : ℕ → ℕ) (t u : ℕ → ℝ)
    (η δ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hδ : 0 < δ)
    (herr : ∀ᶠ n in atTop, errorBound n (cutoff n) η ≤ 1/2)
    (ht : ∀ᶠ n : ℕ in atTop, (4+δ)*Real.log (n : ℝ) ≤ t n)
    (hu : ∀ᶠ n : ℕ in atTop, (4+δ)*Real.log (n : ℝ) ≤ u n) :
    Tendsto (fun n : ℕ => deFinettiCoefficient n (cutoff n) η *
      max (2*Real.exp (-(t n))) (Real.exp (-(u n)))) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ => 2*framePolynomialConstant η * (n : ℝ)^(-δ))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul
      (2*framePolynomialConstant η)
  apply squeeze_zero' _ _ hbound
  · filter_upwards [eventually_ge_atTop 4, herr] with n hn he
    have hcoef : 0 ≤ deFinettiCoefficient n (cutoff n) η := by
      apply div_nonneg (normalizingMass_pos n hn hη0 hη1).le
      linarith
    exact mul_nonneg hcoef (le_max_of_le_left (by positivity))
  · filter_upwards [eventually_ge_atTop 4,herr,ht,hu] with n hn he ht hu
    exact component_error_polynomial_bound n (cutoff n) hn η δ (t n) (u n)
      hη0 hη1 he ht hu

/-- This is the second, square-root term of the literal reduction error.
It vanishes under the same explicit frame-error and parameter hypotheses. -/
theorem component_reduction_error_tendsto_zero (cutoff : ℕ → ℕ) (t u : ℕ → ℝ)
    (η δ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hδ : 0 < δ)
    (herr : ∀ᶠ n in atTop, errorBound n (cutoff n) η ≤ 1/2)
    (ht : ∀ᶠ n : ℕ in atTop, (4+δ)*Real.log (n : ℝ) ≤ t n)
    (hu : ∀ᶠ n : ℕ in atTop, (4+δ)*Real.log (n : ℝ) ≤ u n) :
    Tendsto (fun n : ℕ => 2*Real.sqrt (deFinettiCoefficient n (cutoff n) η *
      max (2*Real.exp (-(t n))) (Real.exp (-(u n))))) atTop (𝓝 0) := by
  have h := component_error_tendsto_zero cutoff t u η δ hη0 hη1 hδ herr ht hu
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h).const_mul 2

end CVQKD.V035

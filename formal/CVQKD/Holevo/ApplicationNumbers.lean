import CVQKD.Holevo.ApplicationParameters
import CVQKD.Holevo.ApplicationTail
import CVQKD.Amplitude.Comparison

/-! Exact finite arithmetic at the original shared-witness moderate-loss anchor.
Every exponential, beta, Gamma, de Finetti and key-length premise is discharged. -/
noncomputable section
namespace CVQKD.HolevoApplication
open JointHolevoPilot CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.Energy CVQKD.Integration
open CVQKD.Amplitude

def energyRadius : ℝ := (modes : ℝ) * (rectangle.upper 0 + rectangle.upper 1)
def qtail : ℝ := photonBallTail (2 * modes) (cutoff + 1) energyRadius
def coefficientUpper : ℝ := 2 ^ 110

def totalSecurityError : ℝ :=
  2 * Real.sqrt qtail +
    2 * Real.sqrt (deFinettiCoefficient modes cutoff eta * amplitudeError thermalT confidenceU) +
    (2 : ℝ) ^ (-(verificationLength : ℤ)) + epsilonPA / 2

theorem energyRadius_upper : energyRadius ≤ 363593000 := by
  have h0 := upper_bounds 0
  have h1 := upper_bounds 1
  norm_num [rationalUpper] at h0 h1
  dsimp [energyRadius, modes]
  linarith

theorem energyRadius_pos : 0 < energyRadius := by
  dsimp [energyRadius]
  exact mul_pos (by norm_num [modes]) (add_pos alice_upper_pos bob_upper_pos)

theorem beta_error_upper : 1 - CVQKD.Gaussian.regularizedBeta modes cutoff eta ≤
    (1 / 2 : ℝ) ^ 256 := by
  have h := CVQKD.Benchmark.beta_survival_le modes cutoff modes_ge_four eta_pos.le eta_lt_one.le
  have he : -((modes - 3 : ℕ) : ℝ) * Real.log 2 +
      ((modes + cutoff - 3 : ℕ) : ℝ) * (1 - eta) ≤ -(256 : ℝ) := by
    have hl := JointHolevoPilot.Numerical.log_two_lower
    norm_num [modes, cutoff, eta] at hl ⊢
    linarith
  exact h.trans ((Real.exp_le_exp.mpr he).trans (CVQKD.Benchmark.exp_neg_nat_le_half_pow 256))

theorem beta_prefactor_upper : CVQKD.Gaussian.Bnk modes cutoff ≤ (2 : ℝ) ^ 176 := by
  norm_num [CVQKD.Gaussian.Bnk, modes, cutoff]

set_option exponentiation.threshold 1024 in
theorem errorBound_upper : errorBound modes cutoff eta ≤ 1 / 64 := by
  have hB := CVQKD.Gaussian.Bnk_nonneg modes_ge_four cutoff
  calc
    _ ≤ CVQKD.Gaussian.Bnk modes cutoff * (1 / 2 : ℝ) ^ 256 :=
      mul_le_mul_of_nonneg_left beta_error_upper hB
    _ ≤ (2 : ℝ) ^ 176 * (1 / 2 : ℝ) ^ 256 :=
      mul_le_mul_of_nonneg_right beta_prefactor_upper (by positivity)
    _ ≤ _ := by norm_num [div_pow]

theorem errorBound_lt_one : errorBound modes cutoff eta < 1 :=
  errorBound_upper.trans_lt (by norm_num)

theorem deFinettiCoefficient_positive : 0 < deFinettiCoefficient modes cutoff eta := by
  apply div_pos
  · norm_num [normalizingMass, CVQKD.Gaussian.aN, modes, eta]
  · linarith [errorBound_upper]

theorem deFinettiCoefficient_upper :
    deFinettiCoefficient modes cutoff eta ≤ coefficientUpper := by
  have hden : 0 < 1 - errorBound modes cutoff eta := by linarith [errorBound_upper]
  apply (div_le_iff₀ hden).mpr
  have hmass : normalizingMass modes eta ≤ coefficientUpper * (63 / 64) := by
    norm_num [normalizingMass, CVQKD.Gaussian.aN, modes, eta, coefficientUpper]
  have hc : 0 ≤ coefficientUpper := by norm_num [coefficientUpper]
  have h := mul_le_mul_of_nonneg_left (show (63 / 64 : ℝ) ≤ 1 - errorBound modes cutoff eta by
    linarith [errorBound_upper]) hc
  exact hmass.trans h

theorem qtail_nonneg : 0 ≤ qtail := photonBallTail_nonneg _ _ _

theorem qtail_upper : qtail ≤ (1 / 2 : ℝ) ^ 256 := by
  have h := photonBallTail_le_exp_tenth (by norm_num [modes] : 1 ≤ 2 * modes)
    (cutoff + 1) energyRadius
  have hl : (2 / 21 : ℝ) ≤ Real.log (11 / 10) := by
    have hlog := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
    norm_num at hlog ⊢
    exact hlog
  have he : energyRadius / 10 - ((2 * modes + (cutoff + 1) : ℕ) : ℝ) * Real.log (11 / 10) ≤
      -(256 : ℝ) := by
    have hr := energyRadius_upper
    norm_num [modes, cutoff]
    linarith
  exact h.trans ((Real.exp_le_exp.mpr he).trans (CVQKD.Benchmark.exp_neg_nat_le_half_pow 256))

set_option exponentiation.threshold 640 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem log_two_upper : Real.log 2 ≤ (127 / 183 : ℝ) := by
  have h := JointHolevoPilot.log_upper_from_power (2 : ℝ) (50054182 / 50000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

theorem exp_neg_127_upper : Real.exp (-127) ≤ (1 / 2 : ℝ) ^ 183 := by
  rw [CVQKD.Benchmark.half_pow_eq_exp]
  apply Real.exp_le_exp.mpr
  have h := log_two_upper
  norm_num
  linarith

theorem amplitudeError_positive : 0 < amplitudeError thermalT confidenceU := by
  unfold amplitudeError
  positivity

set_option exponentiation.threshold 1024 in
theorem amplitudeError_upper : amplitudeError thermalT confidenceU ≤ (1 / 2 : ℝ) ^ 179 := by
  have hd : amplitudeError thermalT confidenceU = 16 * Real.exp (-127) := by
    norm_num [amplitudeError, thermalT, confidenceU]
    ring
  rw [hd]
  have h := mul_le_mul_of_nonneg_left exp_neg_127_upper (by norm_num : (0 : ℝ) ≤ 16)
  norm_num [div_pow] at h ⊢
  linarith

set_option exponentiation.threshold 1024 in
theorem transfer_product_upper :
    deFinettiCoefficient modes cutoff eta * amplitudeError thermalT confidenceU ≤
      (1 / 2 : ℝ) ^ 69 := by
  calc
    _ ≤ coefficientUpper * (1 / 2 : ℝ) ^ 179 :=
      mul_le_mul deFinettiCoefficient_upper amplitudeError_upper
        amplitudeError_positive.le (by norm_num [coefficientUpper])
    _ = _ := by norm_num [coefficientUpper, div_pow]

theorem qtail_sqrt_upper : Real.sqrt qtail ≤ (1 / 2 : ℝ) ^ 128 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa only [← pow_mul] using qtail_upper

theorem transfer_sqrt_upper :
    Real.sqrt (deFinettiCoefficient modes cutoff eta * amplitudeError thermalT confidenceU) ≤
      3 / 2 ^ 36 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · exact transfer_product_upper.trans (by norm_num [div_pow])

/-- Literal improved sum at fixed original u=127. No accepted-state normalization. -/
theorem totalSecurityError_le : totalSecurityError ≤ 1 / 10 ^ 10 := by
  have hs := qtail_sqrt_upper
  have ht := transfer_sqrt_upper
  dsimp [totalSecurityError]
  norm_num [verificationLength, epsilonPA, div_pow] at hs ht ⊢
  linarith

theorem deFinetti_log_upper :
    Real.logb 2 (deFinettiCoefficient modes cutoff eta) ≤ 110 := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    deFinettiCoefficient_positive deFinettiCoefficient_upper
  have he : Real.logb 2 coefficientUpper = 110 := by
    rw [coefficientUpper, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  exact h.trans_eq he

theorem thermalPenalty_upper :
    (4 * Real.sqrt ((modes : ℝ) * thermalT) + thermalT) / Real.log 2 ≤ (650900 : ℝ) := by
  have hs : Real.sqrt ((modes : ℝ) * thermalT) ≤ (112695 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num [modes, thermalT]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  have hl := JointHolevoRefined.Numerical405.log_two_lower
  norm_num [JointHolevoRefined.Numerical405.logTwoLower, thermalT] at hl hs ⊢
  linarith

theorem privacy_log_exact : Real.logb 2 (1 / epsilonPA) = 40 := by
  rw [epsilonPA, one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- All non-Holevo, non-syndrome overhead is at most 651200 bits. -/
theorem overhead_upper :
    (4 * Real.sqrt ((modes : ℝ) * thermalT) + thermalT) / Real.log 2 +
      Real.logb 2 (deFinettiCoefficient modes cutoff eta) + (verificationLength : ℝ) +
      2 * Real.logb 2 (1 / epsilonPA) ≤ 651200 := by
  rw [privacy_log_exact]
  have ht := thermalPenalty_upper
  have hc := deFinetti_log_upper
  norm_num [verificationLength] at ht hc ⊢
  linarith

/-- Original logarithmic condition follows from the displayed integer budget. -/
theorem key_length_inequality (m ell : ℕ) (hbudget : m + ell ≤ leakageKeyBudget) :
    (ell : ℝ) ≤ 2 * (modes : ℝ) - certificateExponent modes chiBar thermalT -
      Real.logb 2 (deFinettiCoefficient modes cutoff eta) - (m : ℝ) -
      (verificationLength : ℝ) - 2 * Real.logb 2 (1 / epsilonPA) := by
  have hb : (m : ℝ) + (ell : ℝ) ≤ (leakageKeyBudget : ℝ) := by exact_mod_cast hbudget
  have ho := overhead_upper
  norm_num [leakageKeyBudget] at hb
  dsimp [certificateExponent, modes, chiBar] at *
  linarith

theorem requested_budget_sufficient (m ell : ℕ) (hbudget : m + ell ≤ 158500000) :
    m + ell ≤ leakageKeyBudget := hbudget.trans (by norm_num [leakageKeyBudget])

end CVQKD.HolevoApplication

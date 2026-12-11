import CVQKD.Benchmark.Parameters
import CVQKD.Benchmark.ScalarTails
import CVQKD.Integration.ThresholdFields
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Fully explicit scalar inequalities for the existing finite-key theorem.
The exact beta error, a_n/12 coefficient, Gamma CDF and security constants are
retained. The code/decoder and its performance do not enter these inequalities. -/
noncomputable section
namespace CVQKD.Benchmark
open CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.Energy CVQKD.Integration

def energyRadius : ℝ := (modes : ℝ) * (rectangle.upper 0 + rectangle.upper 1)
def qtail : ℝ := photonBallTail (2 * modes) (cutoff + 1) energyRadius
def coefficientUpper : ℝ := 2 ^ 128

def resourceError : ℝ := qtail + 2 * Real.sqrt qtail +
  2 * Real.sqrt (deFinettiCoefficient modes cutoff eta * certificateError thermalT confidenceU)

def totalSecurityError : ℝ := resourceError +
  2 * (2 : ℝ) ^ (-(verificationLength : ℤ)) + epsilonPA / 2

theorem beta_error_upper : 1 - CVQKD.Gaussian.regularizedBeta modes cutoff eta ≤
    (1 / 2 : ℝ) ^ 256 := by
  have h := beta_survival_le modes cutoff modes_ge_four eta_pos.le eta_lt_one.le
  have he : -((modes - 3 : ℕ) : ℝ) * Real.log 2 +
      ((modes + cutoff - 3 : ℕ) : ℝ) * (1 - eta) ≤ -(256 : ℝ) := by
    have hl := log_two_lower
    norm_num [modes, cutoff, eta]
    linarith
  exact h.trans ((Real.exp_le_exp.mpr he).trans (exp_neg_nat_le_half_pow 256))

theorem beta_prefactor_upper : CVQKD.Gaussian.Bnk modes cutoff ≤ (2 : ℝ) ^ 176 := by
  norm_num [CVQKD.Gaussian.Bnk, modes, cutoff]

-- Only fixed powers through 256 are evaluated; the enormous distribution
-- parameters stay symbolic in the tail arguments.
set_option exponentiation.threshold 1024 in
theorem errorBound_le_half : errorBound modes cutoff eta ≤ 1 / 2 := by
  have hB := CVQKD.Gaussian.Bnk_nonneg modes_ge_four cutoff
  calc
    _ ≤ CVQKD.Gaussian.Bnk modes cutoff * (1 / 2 : ℝ) ^ 256 :=
      mul_le_mul_of_nonneg_left beta_error_upper hB
    _ ≤ (2 : ℝ) ^ 176 * (1 / 2 : ℝ) ^ 256 :=
      mul_le_mul_of_nonneg_right beta_prefactor_upper (by positivity)
    _ ≤ _ := by norm_num [div_pow]

theorem errorBound_lt_one : errorBound modes cutoff eta < 1 :=
  errorBound_le_half.trans_lt (by norm_num)

theorem deFinettiCoefficient_positive : 0 < deFinettiCoefficient modes cutoff eta := by
  apply div_pos
  · norm_num [normalizingMass, CVQKD.Gaussian.aN, modes, eta]
  · linarith [errorBound_le_half]

/-- The actual coefficient is bounded through the actual normalizing mass and
the already proved lower bound on its denominator. No historical K^4/50 is used. -/
theorem deFinettiCoefficient_upper :
    deFinettiCoefficient modes cutoff eta ≤ coefficientUpper := by
  have hden : 0 < 1 - errorBound modes cutoff eta := by linarith [errorBound_le_half]
  apply (div_le_iff₀ hden).mpr
  have hmass : normalizingMass modes eta ≤ coefficientUpper / 2 := by
    norm_num [normalizingMass, CVQKD.Gaussian.aN, modes, eta, coefficientUpper]
  have hc : 0 ≤ coefficientUpper := by norm_num [coefficientUpper]
  have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - errorBound modes cutoff eta by
    linarith [errorBound_le_half]) hc
  linarith

theorem energyRadius_pos : 0 < energyRadius := by
  norm_num [energyRadius, modes, rectangle, centre, variance, width]

theorem qtail_nonneg : 0 ≤ qtail := photonBallTail_nonneg _ _ _

theorem qtail_upper : qtail ≤ (1 / 2 : ℝ) ^ 256 := by
  have hm : 1 ≤ 2 * modes := by norm_num [modes]
  have h := photonBallTail_le_exp_half_pow hm (cutoff + 1) energyRadius
  rw [half_pow_eq_exp, ← Real.exp_add] at h
  have he : energyRadius + -((2 * modes + (cutoff + 1) : ℕ) : ℝ) * Real.log 2 ≤
      -(256 : ℝ) := by
    have hl := log_two_lower
    norm_num [energyRadius, modes, cutoff, rectangle, centre, variance, width]
    linarith
  exact h.trans ((Real.exp_le_exp.mpr he).trans (exp_neg_nat_le_half_pow 256))

theorem certificateError_positive : 0 < certificateError thermalT confidenceU := by
  unfold certificateError
  positivity

set_option exponentiation.threshold 1024 in
theorem certificateError_upper : certificateError thermalT confidenceU ≤ (1 / 2 : ℝ) ^ 252 := by
  have he := exp_neg_nat_le_half_pow 256
  have hd : certificateError thermalT confidenceU = 16 * Real.exp (-256) := by
    norm_num [certificateError, thermalT, confidenceU]
    ring
  rw [hd]
  have h := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 16)
  norm_num [div_pow] at h ⊢
  linarith

set_option exponentiation.threshold 1024 in
theorem transfer_product_upper :
    deFinettiCoefficient modes cutoff eta * certificateError thermalT confidenceU ≤
      (1 / 2 : ℝ) ^ 124 := by
  calc
    _ ≤ coefficientUpper * (1 / 2 : ℝ) ^ 252 :=
      mul_le_mul deFinettiCoefficient_upper certificateError_upper
        certificateError_positive.le (by norm_num [coefficientUpper])
    _ = _ := by norm_num [coefficientUpper, div_pow]

theorem qtail_sqrt_upper : Real.sqrt qtail ≤ (1 / 2 : ℝ) ^ 128 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa only [← pow_mul] using qtail_upper

theorem transfer_sqrt_upper :
    Real.sqrt (deFinettiCoefficient modes cutoff eta * certificateError thermalT confidenceU) ≤
      (1 / 2 : ℝ) ^ 62 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa only [← pow_mul] using transfer_product_upper

/-- The literal sum of the energy, de Finetti/thermal, two verification and PA
terms is bounded, without normalising the accepted output. -/
theorem totalSecurityError_le : totalSecurityError ≤ 1 / 10 ^ 10 := by
  have hq := qtail_upper
  have hs := qtail_sqrt_upper
  have ht := transfer_sqrt_upper
  dsimp [totalSecurityError, resourceError]
  norm_num [verificationLength, epsilonPA, div_pow] at hq hs ht ⊢
  linarith

theorem deFinetti_log_upper :
    Real.logb 2 (deFinettiCoefficient modes cutoff eta) ≤ 128 := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    deFinettiCoefficient_positive deFinettiCoefficient_upper
  have he : Real.logb 2 coefficientUpper = 128 := by
    rw [coefficientUpper, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  exact h.trans_eq he

theorem thermalPenalty_upper :
    (4 * Real.sqrt ((modes : ℝ) * thermalT) + thermalT) / Real.log 2 ≤ (2 : ℝ) ^ 21 := by
  have hs : Real.sqrt ((modes : ℝ) * thermalT) ≤ (230000 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num [modes, thermalT]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  have hl := log_two_lower
  norm_num [thermalT] at hs ⊢
  linarith

theorem privacy_log_exact : Real.logb 2 (1 / epsilonPA) = 40 := by
  rw [epsilonPA, one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- The original logarithmic key-length inequality, for every literal syndrome
length within the fixed upper budget. This has no coding-performance premise. -/
theorem key_length_inequality (m : ℕ) (hm : m ≤ syndromeBudget) :
    (keyLength : ℝ) ≤ 2 * (modes : ℝ) - certificateExponent modes chiBar thermalT -
      Real.logb 2 (deFinettiCoefficient modes cutoff eta) - (m : ℝ) -
      (verificationLength : ℝ) - 2 * Real.logb 2 (1 / epsilonPA) := by
  have hmR : (m : ℝ) ≤ (syndromeBudget : ℝ) := by exact_mod_cast hm
  have ht : certificateExponent modes chiBar thermalT ≤ (modes : ℝ) * (3 / 4) + (2 : ℝ) ^ 21 := by
    dsimp [certificateExponent, chiBar]
    linarith [thermalPenalty_upper]
  have hc := deFinetti_log_upper
  have hnum : (keyLength : ℝ) ≤ 2 * (modes : ℝ) - ((modes : ℝ) * (3 / 4) + (2 : ℝ) ^ 21) -
      128 - (syndromeBudget : ℝ) - verificationLength - 2 * 40 := by
    norm_num [keyLength, modes, syndromeBudget, verificationLength]
  rw [privacy_log_exact]
  linarith

end CVQKD.Benchmark

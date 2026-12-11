import CVQKD.HolevoScore.ApplicationParameters
import CVQKD.HolevoScore.Certificate

/-! Exact frame, energy and leakage arithmetic for the changed score protocol.
The photon tail is recomputed at 363800000. No external PASS or optimized
coefficient is used as a proof premise. -/
noncomputable section
set_option exponentiation.threshold 1024
namespace CVQKD.HolevoScore.Application
open CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.Energy CVQKD.Amplitude
open CVQKD.SecondSimplification CVQKD.Integration

def qtail : ℝ := photonBallTail (2*modes) (cutoff+1) energyRadius

def totalSecurityError : ℝ :=
  amplitudeResourceError modes cutoff eta energyRadius (HolevoScore.componentError thermalT confidenceU) +
    (2 : ℝ)^(-(verificationLength : ℤ)) + epsilonPA/2

theorem errorBound_lt_one : errorBound modes cutoff eta < 1 :=
  CVQKD.HolevoApplication.errorBound_lt_one

theorem deFinettiCoefficient_positive : 0 < deFinettiCoefficient modes cutoff eta :=
  CVQKD.HolevoApplication.deFinettiCoefficient_positive

theorem deFinettiCoefficient_upper : deFinettiCoefficient modes cutoff eta ≤ (2 : ℝ)^110 :=
  CVQKD.HolevoApplication.deFinettiCoefficient_upper

theorem qtail_upper : qtail ≤ (1/2 : ℝ)^256 := by
  have h := CVQKD.HolevoApplication.photonBallTail_le_exp_tenth
    (by norm_num [modes, JointHolevoPilot.modes] : 1 ≤ 2*modes) (cutoff+1) energyRadius
  have hl : (2/21 : ℝ) ≤ Real.log (11/10) := by
    have hb := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/10)
    norm_num at hb ⊢
    exact hb
  have he : energyRadius/10 - ((2*modes+(cutoff+1) : ℕ) : ℝ)*Real.log (11/10) ≤ -(256 : ℝ) := by
    rw [energyRadius_exact]
    norm_num [modes, JointHolevoPilot.modes, cutoff, CVQKD.HolevoApplication.cutoff]
    linarith
  exact h.trans ((Real.exp_le_exp.mpr he).trans (CVQKD.Benchmark.exp_neg_nat_le_half_pow 256))

theorem componentError_positive : 0 < HolevoScore.componentError thermalT confidenceU := by
  unfold HolevoScore.componentError
  positivity

theorem componentError_upper : HolevoScore.componentError thermalT confidenceU ≤ (1/2 : ℝ)^182 := by
  have h := CVQKD.HolevoApplication.exp_neg_127_upper
  dsimp [HolevoScore.componentError, thermalT, CVQKD.HolevoApplication.thermalT, confidenceU]
  apply max_le
  · norm_num [div_pow] at h ⊢
    linarith
  · norm_num [div_pow] at h ⊢
    linarith

theorem transfer_product_upper :
    deFinettiCoefficient modes cutoff eta * HolevoScore.componentError thermalT confidenceU ≤
      (1/2 : ℝ)^72 := by
  calc
    _ ≤ (2 : ℝ)^110 * (1/2 : ℝ)^182 :=
      mul_le_mul deFinettiCoefficient_upper componentError_upper componentError_positive.le (by positivity)
    _ = _ := by norm_num [div_pow]

theorem qtail_sqrt_upper : Real.sqrt qtail ≤ (1/2 : ℝ)^128 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa only [← pow_mul] using qtail_upper

theorem transfer_sqrt_upper :
    Real.sqrt (deFinettiCoefficient modes cutoff eta * HolevoScore.componentError thermalT confidenceU) ≤
      (1/2 : ℝ)^36 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa only [← pow_mul] using transfer_product_upper

/-- All actual-output errors at the new radius are below 10^-10. -/
theorem totalSecurityError_le : totalSecurityError ≤ 1/10^10 := by
  have hq := qtail_sqrt_upper
  have ht := transfer_sqrt_upper
  dsimp [totalSecurityError, amplitudeResourceError]
  change 2*Real.sqrt qtail + _ + _ + _ ≤ _
  norm_num [verificationLength, CVQKD.HolevoApplication.verificationLength,
    epsilonPA, CVQKD.HolevoApplication.epsilonPA, div_pow] at hq ht ⊢
  linarith

/-- Reuse the conservative 651200-bit overhead without tightening constants. -/
theorem overhead_upper :
    (4*Real.sqrt ((modes : ℝ)*thermalT)+thermalT)/Real.log 2 +
      Real.logb 2 (deFinettiCoefficient modes cutoff eta)+(verificationLength : ℝ)+
      2*Real.logb 2 (1/epsilonPA) ≤ 651200 := CVQKD.HolevoApplication.overhead_upper

theorem key_length_inequality (m ell : ℕ) (hbudget : m+ell ≤ leakageKeyBudget) :
    (ell : ℝ) ≤ 2*(modes : ℝ)-exponent modes chiBar thermalT -
      Real.logb 2 (deFinettiCoefficient modes cutoff eta)-(m : ℝ)-(verificationLength : ℝ)-
      2*Real.logb 2 (1/epsilonPA) := by
  have hb : (m : ℝ)+(ell : ℝ) ≤ (leakageKeyBudget : ℝ) := by exact_mod_cast hbudget
  have ho := overhead_upper
  have he := exponent_le_certificateExponent modes chiBar thermalT
  norm_num [leakageKeyBudget] at hb
  dsimp [certificateExponent] at he
  have hm : (modes : ℝ)*chiBar = 37200000 := by norm_num [modes, JointHolevoPilot.modes, chiBar]
  rw [hm] at he
  have hn : 2*(modes : ℝ) = 200000000 := by norm_num [modes, JointHolevoPilot.modes]
  rw [hn]
  linarith

end CVQKD.HolevoScore.Application

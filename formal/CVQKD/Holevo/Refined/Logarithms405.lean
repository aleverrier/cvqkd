import CVQKD.Holevo.Refined.Majorant

/-! Exact proposed data; all inequalities are proved against Real.log. -/
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 640
namespace JointHolevoRefined.Numerical405
open JointHolevoPilot CVQKD.Parallel.Probability

def plusAdd : ℝ := (987 / 3125 : ℝ)

theorem plus_log_add : Real.log (13713 / 10000 : ℝ) ≤ plusAdd := by
  have h := log_upper_from_power (13713 / 10000 : ℝ) (2000987 / 2000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [plusAdd] at h ⊢
  exact h

def plusSlope : ℝ := (4087 / 3125 : ℝ)

theorem plus_log_ratio : Real.log (13713 / 3713 : ℝ) ≤ plusSlope := by
  have h := log_upper_from_power (13713 / 3713 : ℝ) (2004087 / 2000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [plusSlope] at h ⊢
  exact h

def minusAdd : ℝ := (2019 / 156250 : ℝ)

theorem minus_log_add : Real.log (1013 / 1000 : ℝ) ≤ minusAdd := by
  have h := log_upper_from_power (1013 / 1000 : ℝ) (100002019 / 100000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [minusAdd] at h ⊢
  exact h

def minusSlope : ℝ := (682903 / 156250 : ℝ)

theorem minus_log_ratio : Real.log (1013 / 13 : ℝ) ≤ minusSlope := by
  have h := log_upper_from_power (1013 / 13 : ℝ) (100682903 / 100000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [minusSlope] at h ⊢
  exact h

def conditionalAdd : ℝ := (4945280 / 25007727 : ℝ)

theorem conditional_log_add : conditionalAdd ≤ Real.log (12187 / 10000 : ℝ) := by
  have h := log_lower_from_power (12187 / 10000 : ℝ) (25007727 / 25000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [conditionalAdd] at h ⊢
  exact h

def conditionalSelf : ℝ := (-118613 / 78125 : ℝ)

theorem conditional_log_self : Real.log (2187 / 10000 : ℝ) ≤ conditionalSelf := by
  have h := log_upper_from_power (2187 / 10000 : ℝ) (49881387 / 50000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [conditionalSelf] at h ⊢
  exact h

def conditionalSlope : ℝ := (82725760 / 50129259 : ℝ)

theorem conditional_slope_log : conditionalSlope ≤ Real.log (1237 / 237 : ℝ) := by
  have h := log_lower_from_power (1237 / 237 : ℝ) (50129259 / 50000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [conditionalSlope] at h ⊢
  exact h

def logTwoLower : ℝ := (34675840 / 50054181 : ℝ)

theorem log_two_lower : logTwoLower ≤ Real.log (2 / 1 : ℝ) := by
  have h := log_lower_from_power (2 / 1 : ℝ) (50054181 / 50000000 : ℝ) 640
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logTwoLower] at h ⊢
  exact h

def conditionalEntropyLower : ℝ := (11195617660037737 / 19537286718750000 : ℝ)

theorem conditional_entropy_lower :
    conditionalEntropyLower ≤ bosonicEntropyNats (2187 / 10000 : ℝ) := by
  have h := sub_le_sub (mul_le_mul_of_nonneg_left conditional_log_add (by norm_num : (0 : ℝ) ≤ (12187 / 10000 : ℝ)))
    (mul_le_mul_of_nonneg_left conditional_log_self (by norm_num : (0 : ℝ) ≤ (2187 / 10000 : ℝ)))
  norm_num [conditionalEntropyLower, conditionalAdd, conditionalSelf, bosonicEntropyNats] at h ⊢
  exact h

theorem conditional_slope_pos : 0 < conditionalSlope := by norm_num [conditionalSlope]

end JointHolevoRefined.Numerical405

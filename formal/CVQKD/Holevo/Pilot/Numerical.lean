import CVQKD.Holevo.Pilot.Entropy

/-! Generated rational data; every inequality is proved below. -/
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace JointHolevoPilot.Numerical
open CVQKD.Parallel.Probability

theorem plus_log_add : Real.log (3451 / 2500 : ℝ) ≤ (126007 / 390625 : ℝ) := by
  have h := log_upper_from_power (3451 / 2500 : ℝ) (100126007 / 100000000 : ℝ) 256
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem plus_log_self : (-2411776 / 2490579 : ℝ) ≤ Real.log (951 / 2500 : ℝ) := by
  have h := log_lower_from_power (951 / 2500 : ℝ) (2490579 / 2500000 : ℝ) 256
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem minus_log_add : Real.log (101451 / 100000 : ℝ) ≤ (5628 / 390625 : ℝ) := by
  have h := log_upper_from_power (101451 / 100000 : ℝ) (25001407 / 25000000 : ℝ) 256
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem minus_log_self : (-419811584 / 98360111 : ℝ) ≤ Real.log (1451 / 100000 : ℝ) := by
  have h := log_lower_from_power (1451 / 100000 : ℝ) (98360111 / 100000000 : ℝ) 256
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem conditional_log_add : (19785984 / 100077289 : ℝ) ≤ Real.log (12187 / 10000 : ℝ) := by
  have h := log_lower_from_power (12187 / 10000 : ℝ) (100077289 / 100000000 : ℝ) 256
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem conditional_log_self : Real.log (2187 / 10000 : ℝ) ≤ (-592011 / 390625 : ℝ) := by
  have h := log_upper_from_power (2187 / 10000 : ℝ) (99407989 / 100000000 : ℝ) 256
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem log_two_lower : (69408512 / 100271127 : ℝ) ≤ Real.log (2 / 1 : ℝ) := by
  have h := log_lower_from_power (2 / 1 : ℝ) (100271127 / 100000000 : ℝ) 256
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem entropy_numerical_bound :
    bosonicEntropyNats (951 / 2500 : ℝ) + bosonicEntropyNats (1451 / 100000 : ℝ) -
      bosonicEntropyNats (2187 / 10000 : ℝ) ≤ (23 / 50 : ℝ) * Real.log 2 := by
  have h1 := plus_log_add
  have h2 := plus_log_self
  have h3 := minus_log_add
  have h4 := minus_log_self
  have h5 := conditional_log_add
  have h6 := conditional_log_self
  have h7 := log_two_lower
  norm_num [bosonicEntropyNats] at *
  linarith

end JointHolevoPilot.Numerical

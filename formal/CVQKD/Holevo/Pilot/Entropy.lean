import CVQKD.Parallel.Probability.ThermalEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy monotonicity includes occupation zero. Logarithmic enclosures are
proved against Real.log using positive rational powers, with no external oracle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JointHolevoPilot
open CVQKD.Parallel.Probability

theorem continuous_bosonicEntropy : Continuous bosonicEntropyNats := by
  exact (Real.continuous_mul_log.comp (continuous_id.add_const 1)).sub
    Real.continuous_mul_log

theorem bosonicEntropy_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt bosonicEntropyNats (Real.log (x + 1) - Real.log x) x := by
  have hp : x + 1 ≠ 0 := by linarith
  have hi : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have ha : HasDerivAt (fun y : ℝ => y + 1) 1 x := hi.add_const 1
  convert! (ha.mul (ha.log hp)).sub (hi.mul (hi.log hx.ne')) using 1
  simp [hp, hx.ne']

theorem bosonicEntropy_monotone : MonotoneOn bosonicEntropyNats (Set.Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    continuous_bosonicEntropy.continuousOn
      (f' := fun x => Real.log (x + 1) - Real.log x)
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    exact (bosonicEntropy_derivative hx0).hasDerivWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    exact sub_nonneg.mpr (Real.log_le_log hx0 (by linarith))

theorem log_upper_from_power (x q : ℝ) (n : ℕ) (hx : 0 < x) (hq : 0 < q)
    (hp : x ≤ q ^ n) : Real.log x ≤ (n : ℝ) * (q - 1) := by
  calc
    Real.log x ≤ Real.log (q ^ n) := Real.log_le_log hx hp
    _ = (n : ℝ) * Real.log q := Real.log_pow q n
    _ ≤ (n : ℝ) * (q - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (Nat.cast_nonneg n)

theorem log_lower_from_power (x q : ℝ) (n : ℕ) (_hx : 0 < x) (hq : 0 < q)
    (hp : q ^ n ≤ x) : (n : ℝ) * (1 - 1 / q) ≤ Real.log x := by
  calc
    (n : ℝ) * (1 - 1 / q) ≤ (n : ℝ) * Real.log q :=
      mul_le_mul_of_nonneg_left (by simpa using Real.one_sub_inv_le_log_of_pos hq)
        (Nat.cast_nonneg n)
    _ = Real.log (q ^ n) := (Real.log_pow q n).symm
    _ ≤ Real.log x := Real.log_le_log (pow_pos hq n) hp

end JointHolevoPilot

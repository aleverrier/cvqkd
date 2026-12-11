import CVQKD.Holevo.Pilot.Entropy
import CVQKD.Holevo.Pilot.Domain
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Elementary scalar real-analysis route. No channel or data-processing
hypothesis is introduced. Boundary occupations are handled by continuity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CVQKD.ThreeStatistic
open CVQKD.Parallel.Probability JointHolevoPilot

/-- Concavity of log, expressed through the existing real Bernoulli inequality. -/
theorem log_scaled_one_add {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    Real.log (1 + y * x) ≤ y * Real.log (1 + x) := by
  have h := one_add_mul_self_le_rpow_one_add (s := x) (by linarith) hy
  have hp : 0 < 1 + y * x := by nlinarith
  have hl := Real.log_le_log hp h
  rwa [Real.log_rpow (by linarith : 0 < 1 + x)] at hl

theorem occupation_log_upper {p : ℝ} (hp : 0 < p) :
    p * Real.log (1 + 1 / p) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / p by positivity)) hp.le
  convert! h using 1
  field_simp
  ring

theorem occupation_log_lower {p : ℝ} (hp : 0 < p) :
    1 ≤ (p + 1) * Real.log (1 + 1 / p) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / p by positivity))
    (show 0 ≤ p + 1 by linarith)
  convert! h using 1
  field_simp
  ring

/-- Interior derivative sign for the unsorted occupations. -/
theorem occupation_derivative_inequality {p q b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : q + 1 ≤ b) :
    ((p + q + 1) / b) * Real.log (1 + b / (p * (q + 1))) ≤
      Real.log (1 + 1 / p) + Real.log (1 + 1 / q) := by
  have hb0 : 0 < b := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hscale := log_scaled_one_add (x := 1 / p) (by positivity)
    (y := b / (q + 1)) ((le_div_iff₀ hq1).mpr (by simpa using hb))
  have he : b / (q + 1) * (1 / p) = b / (p * (q + 1)) := by field_simp
  rw [he] at hscale
  have h := mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ (p + q + 1) / b by positivity)
  have hu := occupation_log_upper hp
  have hl := occupation_log_lower hq
  have hf : ((p + q + 1) / b) * (b / (q + 1) * Real.log (1 + 1 / p)) =
      Real.log (1 + 1 / p) + p * Real.log (1 + 1 / p) / (q + 1) := by
    field_simp
    ring
  rw [hf] at h
  have hh : p * Real.log (1 + 1 / p) / (q + 1) ≤ Real.log (1 + 1 / q) :=
    (div_le_iff₀ hq1).mpr (by nlinarith)
  linarith

/-- Entropy difference before conversion from nats to bits. -/
def occupationHolevo (a b s : ℝ) : ℝ :=
  bosonicEntropyNats (s + a - b) + bosonicEntropyNats s -
    bosonicEntropyNats ((s + a - b) * (s + 1) / b)

theorem continuous_occupationHolevo (a b : ℝ) : Continuous (occupationHolevo a b) := by
  unfold occupationHolevo
  exact ((continuous_bosonicEntropy.comp (by fun_prop)).add continuous_bosonicEntropy).sub
    (continuous_bosonicEntropy.comp (by fun_prop))

theorem occupationHolevo_derivative (a b s : ℝ) (hp : 0 < s + a - b)
    (hs : 0 < s) (hb : 0 < b) :
    HasDerivAt (occupationHolevo a b)
      (Real.log (1 + 1 / (s + a - b)) + Real.log (1 + 1 / s) -
        ((2 * s + a - b + 1) / b) *
          Real.log (1 + b / ((s + a - b) * (s + 1)))) s := by
  have hs1 : 0 < s + 1 := by linarith
  have hx : 0 < (s + a - b) * (s + 1) / b := by positivity
  have hlog (x : ℝ) (hx : 0 < x) :
      Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
    rw [← Real.log_div (by linarith : x + 1 ≠ 0) hx.ne']
    congr 1
    field_simp
  have hi := hasDerivAt_id s
  have hp' := (hi.add_const a).sub_const b
  have hx' := (hp'.mul (hi.add_const 1)).div_const b
  have h := ((bosonicEntropy_derivative hp).comp s hp').add (bosonicEntropy_derivative hs)
  have h := h.sub ((bosonicEntropy_derivative hx).comp s hx')
  simp only [hlog _ hp, hlog _ hs, hlog _ hx] at h
  have he : 1 / ((s + a - b) * (s + 1) / b) = b / ((s + a - b) * (s + 1)) := by
    rw [one_div, inv_div]
  rw [he] at h
  convert! h using 1
  dsimp [occupationHolevo]
  ring

/-- Continuity supplies zero occupations and pure boundaries, without positivity
premises at the endpoints. -/
theorem occupationHolevo_monotone (a b : ℝ) (hb : 1 ≤ b) :
    MonotoneOn (occupationHolevo a b) (Set.Icc (max 0 (b - a)) (b - 1)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuous_occupationHolevo a b).continuousOn
      (f' := fun s => Real.log (1 + 1 / (s + a - b)) + Real.log (1 + 1 / s) -
        ((2 * s + a - b + 1) / b) *
          Real.log (1 + b / ((s + a - b) * (s + 1))))
  · intro s hs
    rw [interior_Icc] at hs
    have hp : 0 < s + a - b := by have := le_max_right 0 (b-a); linarith [hs.1]
    have hq : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs.1
    exact (occupationHolevo_derivative a b s hp hq (by linarith)).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hp : 0 < s + a - b := by have := le_max_right 0 (b-a); linarith [hs.1]
    have hq : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs.1
    have h := occupation_derivative_inequality hp hq (show s + 1 ≤ b by linarith [hs.2])
    have he : s + a - b + s + 1 = 2 * s + a - b + 1 := by ring
    rw [he] at h
    exact sub_nonneg.mpr h

end CVQKD.ThreeStatistic

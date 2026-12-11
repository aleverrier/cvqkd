import CVQKD.Holevo.Refined.Entropy
import CVQKD.Holevo.Refined.ScalarBounds

/-! A whole-domain affine majorant for the entropy difference. Its logarithm
premises are reusable helper inputs, discharged by exact power certificates in
the named numerical endpoints; the final Holevo bound is never a premise. -/
noncomputable section
namespace JointHolevoRefined
open JointHolevoPilot CVQKD.Parallel.Probability

theorem scalarHolevo_occupations (g : Fin 4 → ℝ) :
    scalarHolevo g = (bosonicEntropyNats (plusOccupation g) +
      bosonicEntropyNats (minusOccupation g) - bosonicEntropyNats (conditionalOccupation g)) /
      Real.log 2 := rfl

theorem entropy_majorant {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint)
    (pa ps ma ms lc c : ℝ)
    (hpa : Real.log (13713 / 10000 : ℝ) ≤ pa)
    (hps : Real.log (13713 / 3713 : ℝ) ≤ ps)
    (hma : Real.log (1013 / 1000 : ℝ) ≤ ma)
    (hms : Real.log (1013 / 13 : ℝ) ≤ ms)
    (hlc : lc ≤ bosonicEntropyNats (2187 / 10000 : ℝ))
    (hc : c ≤ Real.log (1237 / 237 : ℝ)) (hc0 : 0 ≤ c) :
    (1637540 / 1000000 : ℝ) * (bosonicEntropyNats (plusOccupation g) +
      bosonicEntropyNats (minusOccupation g) - bosonicEntropyNats (conditionalOccupation g)) ≤
    (1637540 / 1000000 : ℝ) * (pa + ma - lc + c * (2187 / 10000)) +
      c * (13 / 1000) ^ 2 +
      ((1637540 / 1000000 : ℝ) * ps - c) * plusOccupation g +
      ((1637540 / 1000000 : ℝ) * ms - c * (358276 / 1000000 + 2 * (13 / 1000))) *
        minusOccupation g := by
  have hn := occupations_nonneg hg.1
  have hu := joint_occupation_bounds hg
  have htp := bosonicEntropy_tangent hn.1 (by norm_num : (0 : ℝ) < 3713 / 10000)
  have htm := bosonicEntropy_tangent hn.2.1 (by norm_num : (0 : ℝ) < 13 / 1000)
  norm_num at htp htm
  have hp : bosonicEntropyNats (plusOccupation g) ≤ pa + ps * plusOccupation g := by
    nlinarith only [htp, hpa, mul_le_mul_of_nonneg_left hps hn.1]
  have hm : bosonicEntropyNats (minusOccupation g) ≤ ma + ms * minusOccupation g := by
    nlinarith only [htm, hma, mul_le_mul_of_nonneg_left hms hn.2.1]
  have hline := bosonicEntropy_lower_line (a := (2187 / 10000 : ℝ))
    (b := (237 / 1000 : ℝ)) (x := conditionalOccupation g) (c := c)
    (by norm_num) hu.1 hu.2.1 (by norm_num; exact hc)
  have hq : lc + c * (conditionalOccupation g - 2187 / 10000) ≤
      bosonicEntropyNats (conditionalOccupation g) := by linarith
  have hpT := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1637540 / 1000000)
  have hmT := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1637540 / 1000000)
  have hqT := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 1637540 / 1000000)
  have hcor := mul_le_mul_of_nonneg_left hu.2.2 hc0
  nlinarith only [hpT, hmT, hqT, hcor]

end JointHolevoRefined

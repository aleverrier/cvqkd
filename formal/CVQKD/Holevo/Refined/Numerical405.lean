import CVQKD.Holevo.Refined.Logarithms405

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace JointHolevoRefined.Numerical405
open JointHolevoPilot CVQKD.Parallel.Probability

theorem affine_certificate (D s t : ℝ)
    (hs : (249477 / 125000 : ℝ) ≤ s) (ht : t ≤ (81877 / 50000 : ℝ))
    (hD : 2*(3461 / 1250 : ℝ)*D ≤ (3461 / 1250 : ℝ)^2 + 8*((1393261 / 1000000 : ℝ)-1)*(s+t) - 4*((1393261 / 1000000 : ℝ)^2-1)) :
    (81877 / 50000 : ℝ) * (plusAdd + minusAdd - conditionalEntropyLower + conditionalSlope * (2187 / 10000 : ℝ)) +
      conditionalSlope * (13 / 1000 : ℝ) ^ 2 +
      ((81877 / 50000 : ℝ) * plusSlope - conditionalSlope) * ((D + 2*s - 2*t - 2)/4) +
      ((81877 / 50000 : ℝ) * minusSlope - conditionalSlope * ((89569 / 250000 : ℝ) + 2*(13 / 1000 : ℝ))) * ((D - 2*s + 2*t - 2)/4) ≤ (81877 / 50000 : ℝ) * (81 / 200 : ℝ) * Real.log 2 := by
  have hrat : (81877 / 50000 : ℝ) * (plusAdd + minusAdd - conditionalEntropyLower + conditionalSlope * (2187 / 10000 : ℝ)) +
      conditionalSlope * (13 / 1000 : ℝ) ^ 2 +
      ((81877 / 50000 : ℝ) * plusSlope - conditionalSlope) * ((D + 2*s - 2*t - 2)/4) +
      ((81877 / 50000 : ℝ) * minusSlope - conditionalSlope * ((89569 / 250000 : ℝ) + 2*(13 / 1000 : ℝ))) * ((D - 2*s + 2*t - 2)/4) ≤ (81877 / 50000 : ℝ) * (81 / 200 : ℝ) * logTwoLower := by
    norm_num [plusAdd, minusAdd, conditionalEntropyLower, conditionalSlope, plusSlope, minusSlope, logTwoLower] at *
    linarith
  have hlog : logTwoLower ≤ Real.log (2 : ℝ) := by simpa using log_two_lower
  have hmul : (81877 / 50000 : ℝ) * (81 / 200 : ℝ) * logTwoLower ≤ (81877 / 50000 : ℝ) * (81 / 200 : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog (by norm_num : 0 ≤ (81877 / 50000 : ℝ) * (81 / 200 : ℝ))
  exact hrat.trans hmul

end JointHolevoRefined.Numerical405

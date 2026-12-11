import CVQKD.HolevoScore.Geometry

/-! Elementary global supporting inequality for the scalar Schur complement.
This is one ingredient of the audited integral proof; it is not itself the
global Holevo majorant or a security theorem. -/
noncomputable section
namespace CVQKD.HolevoScore

def schur (x y r i theta : ℝ) : ℝ := y - (r ^ 2 + i ^ 2) / (x - theta)

def schurTangent (xs ys rs is_ x y r i theta : ℝ) : ℝ :=
  schur xs ys rs is_ theta + (y - ys) +
    (rs ^ 2 + is_ ^ 2) * (x - xs) / (xs - theta) ^ 2 -
    2 * (rs * (r - rs) + is_ * (i - is_)) / (xs - theta)

theorem schur_tangent_remainder (xs ys rs is_ x y r i theta : ℝ)
    (hx : x - theta ≠ 0) (hs : xs - theta ≠ 0) :
    schur x y r i theta - schurTangent xs ys rs is_ x y r i theta =
      -((r - (x-theta)/(xs-theta)*rs)^2 +
        (i - (x-theta)/(xs-theta)*is_)^2)/(x-theta) := by
  unfold schurTangent schur
  field_simp
  ring

theorem schur_le_tangent (xs ys rs is_ x y r i theta : ℝ)
    (hx : theta < x) (hs : theta < xs) :
    schur x y r i theta ≤ schurTangent xs ys rs is_ x y r i theta := by
  apply sub_nonpos.mp
  rw [schur_tangent_remainder xs ys rs is_ x y r i theta
    (sub_pos.mpr hx).ne' (sub_pos.mpr hs).ne']
  apply div_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact (sub_pos.mpr hx).le

theorem schur_tangent_eq_at_reference (xs ys rs is_ theta : ℝ) :
    schurTangent xs ys rs is_ xs ys rs is_ theta = schur xs ys rs is_ theta := by
  simp [schurTangent]

end CVQKD.HolevoScore

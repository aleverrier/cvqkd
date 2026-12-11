import CVQKD.Holevo.Pilot.Entropy

/-! Supporting lines for the actual bosonic entropy. Occupation zero remains
included in the upper bound; no numerical optimizer is used as a premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JointHolevoRefined
open JointHolevoPilot CVQKD.Parallel.Probability

/-- The entropy tangent written with nonnegative coefficient x, avoiding an
uncontrolled sign when replacing its logarithms by rational upper bounds. -/
theorem bosonicEntropy_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    bosonicEntropyNats x ≤ Real.log (y + 1) + x * Real.log ((y + 1) / y) := by
  by_cases hx0 : x = 0
  · subst x
    simpa [bosonicEntropyNats] using (Real.log_nonneg (by linarith : 1 ≤ y + 1))
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hxp : 0 < x + 1 := by linarith
  have hyp : 0 < y + 1 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / (y + 1) by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < y * (x + 1) / (x * (y + 1)) by positivity)) hx
  have he : (x + 1) / (y + 1) - 1 + x * (y * (x + 1) / (x * (y + 1)) - 1) = 0 := by
    field_simp
    ring
  have hsum : Real.log ((x + 1) / (y + 1)) +
      x * Real.log (y * (x + 1) / (x * (y + 1))) ≤ 0 := by linarith
  rw [Real.log_div hxp.ne' hyp.ne',
    Real.log_div (mul_pos hy hxp).ne' (mul_pos hxpos hyp).ne',
    Real.log_mul hy.ne' hxp.ne', Real.log_mul hxpos.ne' hyp.ne'] at hsum
  rw [Real.log_div hyp.ne' hy.ne']
  dsimp [bosonicEntropyNats]
  nlinarith only [hsum]

/-- A derivative lower bound gives a lower affine entropy bound on a closed
positive interval. This is the bound used for the subtracted conditional term. -/
theorem bosonicEntropy_lower_line {a b x c : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hxb : x ≤ b) (hc : c ≤ Real.log ((b + 1) / b)) :
    bosonicEntropyNats a + c * (x - a) ≤ bosonicEntropyNats x := by
  have hab : a ≤ b := hax.trans hxb
  have hb : 0 < b := ha.trans_le hab
  have hmono : MonotoneOn (fun y : ℝ => bosonicEntropyNats y - c*y) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (continuous_bosonicEntropy.sub (continuous_const.mul continuous_id)).continuousOn
        (f' := fun y => Real.log (y + 1) - Real.log y - c)
    · intro y hy
      have hym : y ∈ Set.Icc a b := interior_subset hy
      have hypos : 0 < y := ha.trans_le hym.1
      convert! ((bosonicEntropy_derivative hypos).sub ((hasDerivAt_id y).const_mul c)).hasDerivWithinAt using 1
      simp
    · intro y hy
      have hym : y ∈ Set.Icc a b := interior_subset hy
      have hypos : 0 < y := ha.trans_le hym.1
      have hratio : (b + 1) / b ≤ (y + 1) / y := by
        apply (div_le_div_iff₀ hb hypos).mpr
        nlinarith [hym.2]
      have hlog := hc.trans (Real.log_le_log (by positivity) hratio)
      rw [Real.log_div (by linarith : y + 1 ≠ 0) hypos.ne'] at hlog
      linarith
  have h := hmono ⟨le_rfl, hab⟩ ⟨hax, hxb⟩ hax
  dsimp at h
  linarith

end JointHolevoRefined

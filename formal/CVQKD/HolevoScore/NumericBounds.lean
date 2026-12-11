import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Elementary outward interval rules. Numerical certificate generation supplies
only rational endpoints; Lean proves every arithmetic and logarithm enclosure. -/
noncomputable section
open scoped BigOperators
namespace CVQKD.HolevoScore.NumericBounds

def Bounds (x l u : ℝ) : Prop := l ≤ x ∧ x ≤ u

theorem point (x : ℝ) : Bounds x x x := ⟨le_rfl,le_rfl⟩

theorem add {x y lx ux ly uy l u : ℝ} (hx : Bounds x lx ux) (hy : Bounds y ly uy)
    (hl : l ≤ lx+ly) (hu : ux+uy ≤ u) : Bounds (x+y) l u :=
  ⟨hl.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans hu⟩

theorem sub {x y lx ux ly uy l u : ℝ} (hx : Bounds x lx ux) (hy : Bounds y ly uy)
    (hl : l ≤ lx-uy) (hu : ux-ly ≤ u) : Bounds (x-y) l u :=
  ⟨hl.trans (sub_le_sub hx.1 hy.2), (sub_le_sub hx.2 hy.1).trans hu⟩

theorem neg {x lx ux l u : ℝ} (hx : Bounds x lx ux)
    (hl : l ≤ -ux) (hu : -lx ≤ u) : Bounds (-x) l u :=
  ⟨hl.trans (neg_le_neg hx.2), (neg_le_neg hx.1).trans hu⟩

private theorem mul_le_of_endpoints {x lx ux y u : ℝ} (hx : Bounds x lx ux)
    (hl : lx*y ≤ u) (hu : ux*y ≤ u) : x*y ≤ u := by
  rcases le_total 0 y with hy|hy
  · exact (mul_le_mul_of_nonneg_right hx.2 hy).trans hu
  · exact (mul_le_mul_of_nonpos_right hx.1 hy).trans hl

private theorem le_mul_of_endpoints {x lx ux y l : ℝ} (hx : Bounds x lx ux)
    (hl : l ≤ lx*y) (hu : l ≤ ux*y) : l ≤ x*y := by
  rcases le_total 0 y with hy|hy
  · exact hl.trans (mul_le_mul_of_nonneg_right hx.1 hy)
  · exact hu.trans (mul_le_mul_of_nonpos_right hx.2 hy)

theorem mul {x y lx ux ly uy l u : ℝ} (hx : Bounds x lx ux) (hy : Bounds y ly uy)
    (hl1 : l ≤ lx*ly) (hl2 : l ≤ lx*uy) (hl3 : l ≤ ux*ly) (hl4 : l ≤ ux*uy)
    (hu1 : lx*ly ≤ u) (hu2 : lx*uy ≤ u) (hu3 : ux*ly ≤ u) (hu4 : ux*uy ≤ u) :
    Bounds (x*y) l u := by
  constructor
  · apply le_mul_of_endpoints hx
    · simpa only [mul_comm] using le_mul_of_endpoints hy
        (by simpa only [mul_comm] using hl1) (by simpa only [mul_comm] using hl2)
    · simpa only [mul_comm] using le_mul_of_endpoints hy
        (by simpa only [mul_comm] using hl3) (by simpa only [mul_comm] using hl4)
  · apply mul_le_of_endpoints hx
    · simpa only [mul_comm] using mul_le_of_endpoints hy
        (by simpa only [mul_comm] using hu1) (by simpa only [mul_comm] using hu2)
    · simpa only [mul_comm] using mul_le_of_endpoints hy
        (by simpa only [mul_comm] using hu3) (by simpa only [mul_comm] using hu4)

theorem inv {x lx ux l u : ℝ} (hx : Bounds x lx ux) (hx0 : 0 < lx)
    (hl : l ≤ 1/ux) (hu : 1/lx ≤ u) : Bounds (1/x) l u := by
  have hp : 0 < x := hx0.trans_le hx.1
  exact ⟨hl.trans (one_div_le_one_div_of_le hp hx.2),
    (one_div_le_one_div_of_le hx0 hx.1).trans hu⟩

theorem sqrt {x lx ux l u : ℝ} (hx : Bounds x lx ux) (hx0 : 0 ≤ lx)
    (_hl : 0 ≤ l) (hu : 0 ≤ u) (hl2 : l^2 ≤ lx) (hu2 : ux ≤ u^2) :
    Bounds (Real.sqrt x) l u := by
  have hx' : 0 ≤ x := hx0.trans hx.1
  constructor
  · have hs := Real.sq_sqrt hx'
    have hn := Real.sqrt_nonneg x
    nlinarith [hx.1]
  · exact Real.sqrt_le_iff.mpr ⟨hu,hx.2.trans hu2⟩

theorem log {x lx ux l u : ℝ} (hx : Bounds x lx ux) (hx0 : 0 < lx)
    (hl : l ≤ Real.log lx) (hu : Real.log ux ≤ u) : Bounds (Real.log x) l u :=
  ⟨hl.trans (Real.log_le_log hx0 hx.1),
    (Real.log_le_log (hx0.trans_le hx.1) hx.2).trans hu⟩

theorem log_series {x z l u : ℝ} (n : ℕ) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hx : x = (1+z)/(1-z))
    (hl : l ≤ 2 * ∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1))
    (hu : 2 * ((∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1))+
      z^(2*n+1)/(1-z^2)) ≤ u) : Bounds (Real.log x) l u := by
  have h1 := Real.sum_range_le_log_div hz0 hz1 n
  have h2 := Real.log_div_le_sum_range_add hz0 hz1 n
  rw [← hx] at h1 h2
  constructor <;> linarith

theorem log_normalize {x y : ℝ} (k : ℤ) (hy : 0 < y) (hx : x = (2 : ℝ)^k*y) :
    Real.log x = (k : ℝ)*Real.log 2 + Real.log y := by
  rw [hx, Real.log_mul (by positivity) hy.ne', Real.log_zpow]

end CVQKD.HolevoScore.NumericBounds

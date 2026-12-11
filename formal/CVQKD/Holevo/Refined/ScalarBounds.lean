import CVQKD.Holevo.Pilot.ScalarBounds

/-! Simultaneous covariance relations on the unchanged rational outer region.
Its already proved containment covers exact P6 and original Gamma6. -/
noncomputable section
namespace JointHolevoRefined
open JointHolevoPilot CVQKD.Parallel.Probability

def plusOccupation (g : Fin 4 → ℝ) : ℝ :=
  (((scalarD g + |scalarA g - scalarB g|) / 2) - 1) / 2

def minusOccupation (g : Fin 4 → ℝ) : ℝ :=
  (((scalarD g - |scalarA g - scalarB g|) / 2) - 1) / 2

def conditionalOccupation (g : Fin 4 → ℝ) : ℝ := (scalarConditional g - 1) / 2

theorem occupations_nonneg {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    0 ≤ plusOccupation g ∧ 0 ≤ minusOccupation g ∧ 0 ≤ conditionalOccupation g :=
  physical_occupations_nonneg hg

theorem variance_bounds {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    1995816 / 1000000 ≤ g 0 ∧ g 0 ≤ 2004195 / 1000000 ∧
    1630694 / 1000000 ≤ g 1 ∧ g 1 ≤ 1637540 / 1000000 := by
  have h0 := hg.2 0
  have h1 := hg.2 1
  dsimp [bandLower, bandUpper, sixForm] at h0 h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

theorem variance_order {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    0 ≤ scalarA g - scalarB g := by
  have h := variance_bounds hg
  dsimp [scalarA, scalarB]
  linarith [h.1, h.2.2.2]

theorem plus_linear {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    plusOccupation g = (scalarD g + 2 * g 0 - 2 * g 1 - 2) / 4 := by
  unfold plusOccupation
  rw [abs_of_nonneg (variance_order hg)]
  dsimp [scalarA, scalarB]
  ring

theorem minus_linear {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    minusOccupation g = (scalarD g - 2 * g 0 + 2 * g 1 - 2) / 4 := by
  unfold minusOccupation
  rw [abs_of_nonneg (variance_order hg)]
  dsimp [scalarA, scalarB]
  ring

theorem discriminant_square {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    scalarD g ^ 2 = (scalarA g + scalarB g) ^ 2 - 4 * scalarZ g := by
  have h := physical_spectral_lower hg
  have hpos : 0 < scalarD g := by linarith [abs_nonneg (scalarA g - scalarB g)]
  have hr : 0 ≤ (scalarA g + scalarB g) ^ 2 - 4 * scalarZ g :=
    (Real.sqrt_pos.mp hpos).le
  exact Real.sq_sqrt hr

/-- This exact relation retains the conditional occupation when bounding the
joint entropy. Both imaginary-correlation signs remain inside scalarZ. -/
theorem occupation_product {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    g 1 * conditionalOccupation g = plusOccupation g * (minusOccupation g + 1) := by
  have hD := discriminant_square hg.1
  have ht : g 1 ≠ 0 := by have h := variance_bounds hg; linarith [h.2.2.1]
  rw [plus_linear hg, minus_linear hg]
  dsimp [conditionalOccupation, scalarConditional, scalarA, scalarB, scalarZ] at hD ⊢
  field_simp
  nlinarith only [hD, congrArg (fun x : ℝ => g 1 * x) hD]

/-- Joint spectral and conditional bounds, including the lower affine bound
obtained from p-m >= gap and the nonnegative square (m-0.013)^2. -/
theorem joint_occupation_bounds {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    2187 / 10000 ≤ conditionalOccupation g ∧
    conditionalOccupation g ≤ 237 / 1000 ∧
    plusOccupation g + (358276 / 1000000 + 2 * (13 / 1000)) * minusOccupation g -
      (13 / 1000) ^ 2 ≤ (1637540 / 1000000) * conditionalOccupation g := by
  have hn := occupations_nonneg hg.1
  have hu := rationalJoint_occupations hg
  change plusOccupation g ≤ 3804 / 10000 ∧ minusOccupation g ≤ 1451 / 100000 ∧
    2187 / 10000 ≤ conditionalOccupation g at hu
  have hv := variance_bounds hg
  have he := occupation_product hg
  have hgap : 358276 / 1000000 + minusOccupation g ≤ plusOccupation g := by
    rw [plus_linear hg, minus_linear hg]
    linarith [hv.1, hv.2.2.2]
  have hp : plusOccupation g * (minusOccupation g + 1) ≤
      (3804 / 10000 : ℝ) * (1451 / 100000 + 1) := by
    apply mul_le_mul hu.1 (by linarith [hu.2.1]) (by linarith [hn.2.1])
    norm_num
  have hlo := mul_le_mul_of_nonneg_right hv.2.2.1 hn.2.2
  have hhi := mul_le_mul_of_nonneg_right hv.2.2.2 hn.2.2
  have hgm := mul_le_mul_of_nonneg_right hgap hn.2.1
  refine ⟨hu.2.2, ?_, ?_⟩
  · nlinarith only [he, hp, hlo]
  · nlinarith only [he, hhi, hgm, sq_nonneg (minusOccupation g - 13 / 1000)]

/-- A tangent upper bound for D derived from the simultaneous row constraints.
The discarded imaginary contribution is a nonnegative square, so both signs
and every originally allowed value remain covered. -/
theorem discriminant_affine {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    2 * (3461 / 1250) * scalarD g ≤ (3461 / 1250) ^ 2 +
      8 * (1393261 / 1000000 - 1) * (g 0 + g 1) -
      4 * ((1393261 / 1000000) ^ 2 - 1) := by
  have hv := variance_bounds hg
  have hrow := hg.2 3
  dsimp [bandLower, bandUpper, sixForm] at hrow
  have hf : 0 ≤ 2 * (g 0 + g 1) - (g 0 + g 1 - 2 * g 2) - 1393261 / 1000000 := by
    linarith [hv.1, hv.2.2.1, hrow.2]
  have hp := mul_nonneg (sub_nonneg.mpr hrow.2) hf
  have hprod : (sixForm 2 g - 1) * (sixForm 3 g - 1) ≤
      (2 * (g 0 + g 1) - 1393261 / 1000000 - 1) * (1393261 / 1000000 - 1) := by
    dsimp [sixForm]
    nlinarith only [hp]
  have hs := discriminant_square hg.1
  rw [discriminant_joint_identity] at hs
  nlinarith only [hs, hprod, sq_nonneg (g 3), sq_nonneg (scalarD g - 3461 / 1250)]

end JointHolevoRefined

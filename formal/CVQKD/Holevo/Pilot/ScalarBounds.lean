import CVQKD.Holevo.Pilot.Parameters

noncomputable section
namespace JointHolevoPilot
open CVQKD.Parallel.Probability

def bandLower : Fin 6 → ℝ :=
  ![1995816 / 1000000, 1630694 / 1000000, 5867825 / 1000000,
    1381583 / 1000000, 3624705 / 1000000, 3624705 / 1000000]
def bandUpper : Fin 6 → ℝ :=
  ![2004195 / 1000000, 1637540 / 1000000, 5893832 / 1000000,
    1393261 / 1000000, 3643545 / 1000000, 3643545 / 1000000]

def rationalJoint : Set (Fin 4 → ℝ) :=
  {g | g ∈ physicalParameters ∧ ∀ j : Fin 6,
    bandLower j ≤ sixForm j g ∧ sixForm j g ≤ bandUpper j}

theorem confidence_subset_rationalJoint :
    confidenceSet modes confidenceU exactLower exactUpper ⊆ rationalJoint := by
  intro g hg
  have hphys := hg.1
  rcases hg with ⟨_, e, he, hb⟩
  have her := exact_rectangle_enclosed he
  refine ⟨hphys, fun j => ?_⟩
  have hrow := rectangle_rows her j
  have hv := physical_six_nonneg hphys j
  have hp := mul_le_mul_of_nonneg_right kappaPlus_upper hv
  have hm := mul_le_mul_of_nonneg_right kappaMinus_lower hv
  have hL : rowMin rationalLower rationalUpper j ≤
      (100159501 : ℝ) / 100000000 * sixForm j g := by
    linarith [(hb j).2, hrow.1]
  have hU : (99840626 : ℝ) / 100000000 * sixForm j g ≤
      rowMax rationalLower rationalUpper j := by
    linarith [(hb j).1, hrow.2]
  fin_cases j <;>
    dsimp [rowMin, rowMax, rationalLower, rationalUpper, bandLower, bandUpper] at hL hU ⊢ <;>
    constructor <;> linarith

/-- The rational bands also enclose the exact six-row relaxation P6. Exact
row extrema are witnessed by corners of the original real rectangle. -/
theorem jointOuter_subset_rationalJoint :
    jointOuter modes confidenceU exactLower exactUpper ⊆ rationalJoint := by
  intro g hg
  have hcon : exactLower ≤ exactUpper := rectangle.consistent
  have hkp : 0 < kappaPlus modes confidenceU := by
    dsimp [kappaPlus]
    norm_num [modes, confidenceU]
    positivity
  have hkm := kappaMinus_pos modes confidenceU_pos confidenceU_lt_half
  refine ⟨hg.1, fun j => ?_⟩
  have hlow := rectangle_rows (exact_rectangle_enclosed (minCorner_mem hcon j)) j
  have hhigh := rectangle_rows (exact_rectangle_enclosed (maxCorner_mem hcon j)) j
  rw [rowMin_attained] at hlow
  rw [rowMax_attained] at hhigh
  have hl : rowMin exactLower exactUpper j ≤ sixForm j g * kappaPlus modes confidenceU :=
    (div_le_iff₀ hkp).mp ((le_max_right 0 _).trans (hg.2 j).1)
  have hu : sixForm j g * kappaMinus modes confidenceU ≤ rowMax exactLower exactUpper j :=
    (le_div_iff₀ hkm).mp (hg.2 j).2
  have hv := physical_six_nonneg hg.1 j
  have hp := mul_le_mul_of_nonneg_right kappaPlus_upper hv
  have hm := mul_le_mul_of_nonneg_right kappaMinus_lower hv
  have hL : rowMin rationalLower rationalUpper j ≤
      (100159501 : ℝ) / 100000000 * sixForm j g := by
    nlinarith [hlow.1]
  have hU : (99840626 : ℝ) / 100000000 * sixForm j g ≤
      rowMax rationalLower rationalUpper j := by
    nlinarith [hhigh.2]
  fin_cases j <;>
    dsimp [rowMin, rowMax, rationalLower, rationalUpper, bandLower, bandUpper] at hL hU ⊢ <;>
    constructor <;> linarith

theorem physical_spectral_lower {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    2 + |scalarA g - scalarB g| ≤ scalarD g := by
  have hc : scalarZ g ≤ scalarA g * scalarB g - 1 - |scalarA g - scalarB g| := by
    have he : scalarA g - scalarB g = 2 * g 0 - 2 * g 1 := by
      dsimp [scalarA, scalarB]
      ring
    rw [he]
    exact hg.2.2
  have hr : (2 + |scalarA g - scalarB g|) ^ 2 ≤
      (scalarA g + scalarB g) ^ 2 - 4 * scalarZ g := by
    nlinarith [sq_abs (scalarA g - scalarB g)]
  have h := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq (by positivity)] at h
  exact h

/-- Full physicality implies valid entropy occupations, even on pure boundaries. -/
theorem physical_occupations_nonneg {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    0 ≤ (((scalarD g + |scalarA g - scalarB g|) / 2) - 1) / 2 ∧
    0 ≤ (((scalarD g - |scalarA g - scalarB g|) / 2) - 1) / 2 ∧
    0 ≤ (scalarConditional g - 1) / 2 := by
  have hD := physical_spectral_lower hg
  have ha : 1 ≤ scalarA g := by dsimp [scalarA]; linarith [hg.1]
  have hb : 1 ≤ scalarB g := by dsimp [scalarB]; linarith [hg.2.1]
  have hc : scalarZ g ≤ (scalarA g - 1) * (scalarB g + 1) := by
    have hp := hg.2.2
    dsimp [scalarA, scalarB, scalarZ]
    nlinarith [neg_le_abs (2 * g 0 - 2 * g 1)]
  have hd : 0 < scalarB g + 1 := by linarith
  have hf := (div_le_iff₀ hd).mpr hc
  refine ⟨?_, ?_, ?_⟩
  · linarith [abs_nonneg (scalarA g - scalarB g)]
  · linarith
  · dsimp [scalarConditional]
    linarith

/-- A finite analytic certificate uses joint rows, not independent correlation
and variance extrema. Both imaginary signs are retained by a nonnegative square. -/
theorem rationalJoint_occupations {g : Fin 4 → ℝ} (hg : g ∈ rationalJoint) :
    (((scalarD g + |scalarA g - scalarB g|) / 2) - 1) / 2 ≤ 3804 / 10000 ∧
    (((scalarD g - |scalarA g - scalarB g|) / 2) - 1) / 2 ≤ 1451 / 100000 ∧
    2187 / 10000 ≤ (scalarConditional g - 1) / 2 := by
  have h0 := hg.2 0
  have h1 := hg.2 1
  have h2 := hg.2 2
  have h3 := hg.2 3
  dsimp [bandLower, bandUpper, sixForm] at h0 h1 h2 h3
  have hdif : 0 ≤ scalarA g - scalarB g := by
    dsimp [scalarA, scalarB]
    linarith [h0.1, h1.2]
  have hprod : (sixForm 2 g - 1) * (sixForm 3 g - 1) ≤
      (5893832 / 1000000 - 1 : ℝ) * (1393261 / 1000000 - 1) := by
    apply mul_le_mul
    · dsimp [sixForm]; linarith [h2.2]
    · dsimp [sixForm]; linarith [h3.2]
    · dsimp [sixForm]; linarith [h3.1]
    · norm_num
  have hD : scalarD g ≤ 277457 / 100000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · rw [discriminant_joint_identity]
      nlinarith [sq_nonneg (g 3)]
  have hp : scalarZ g ≤ (scalarA g + 1) * (scalarB g - 1) := by
    have hc := hg.1.2.2
    have hab : 0 ≤ 2 * g 0 - 2 * g 1 := by
      dsimp [scalarA, scalarB] at hdif
      linarith
    rw [abs_of_nonneg hab] at hc
    dsimp [scalarA, scalarB, scalarZ]
    nlinarith
  have hden : 0 < scalarB g + 1 := by
    dsimp [scalarB]
    linarith [h1.1]
  have hc : scalarZ g / (scalarB g + 1) ≤ scalarA g - 14374 / 10000 := by
    apply (div_le_iff₀ hden).mpr
    have hlin : 0 ≤ 2 * scalarA g + (1 - 14374 / 10000) -
        (14374 / 10000 + 1) * scalarB g := by
      dsimp [scalarA, scalarB]
      linarith [h0.1, h1.2]
    nlinarith
  rw [abs_of_nonneg hdif]
  dsimp [scalarA, scalarB] at hD ⊢
  refine ⟨?_, ?_, ?_⟩
  · linarith [h0.2, h1.1]
  · linarith [h0.1, h1.2]
  · dsimp [scalarConditional]
    linarith

end JointHolevoPilot

import CVQKD.Holevo.Pilot.Domain
import CVQKD.Parallel.Reconciliation.AcceptanceBox
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Literal Section-14-style pilot. Nonrational endpoints are retained as real
definitions; a rational outer rectangle is used only after proved containment. -/
noncomputable section
namespace JointHolevoPilot
open CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation

def modes : ℕ := 100000000
def confidenceU : ℝ := 127
def transmission : ℝ := (10 : ℝ) ^ (-(1 : ℝ) / 5)
def centre : Fin 4 → ℝ := ![2, 1 + 201 * transmission / 200,
  Real.sqrt (2 * transmission), 0]
def halfWidth : Fin 4 → ℝ :=
  ![5 * centre 0 / Real.sqrt (modes : ℝ),
    5 * centre 1 / Real.sqrt (modes : ℝ),
    5 * Real.sqrt (centre 0 * centre 1 / (modes : ℝ)),
    5 * Real.sqrt (centre 0 * centre 1 / (modes : ℝ))]
def exactLower : Fin 4 → ℝ := fun j => centre j - halfWidth j
def exactUpper : Fin 4 → ℝ := fun j => centre j + halfWidth j

theorem transmission_pos : 0 < transmission := Real.rpow_pos_of_pos (by norm_num) _

/-- The positive algebraic characterization is derived from the original rpow. -/
theorem transmission_fifth : transmission ^ 5 = (1 : ℝ) / 10 := by
  unfold transmission
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num [Real.rpow_neg_one]

theorem transmission_characterization {t : ℝ} (ht : 0 < t) :
    t = transmission ↔ t ^ 5 = (1 : ℝ) / 10 := by
  constructor
  · rintro rfl
    exact transmission_fifth
  · intro hp
    exact (pow_left_inj₀ ht.le transmission_pos.le (by norm_num : (5 : ℕ) ≠ 0)).mp
      (hp.trans transmission_fifth.symm)

theorem transmission_bounds :
    (63095734 : ℝ) / 100000000 ≤ transmission ∧ transmission ≤ 63095735 / 100000000 := by
  constructor
  · by_contra h
    have hp := pow_le_pow_left₀ transmission_pos.le (le_of_not_ge h) 5
    rw [transmission_fifth] at hp
    norm_num at hp
  · by_contra h
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 63095735 / 100000000)
      (le_of_not_ge h) 5
    rw [transmission_fifth] at hp
    norm_num at hp

theorem confidenceU_pos : 0 < confidenceU := by norm_num [confidenceU]
theorem confidenceU_lt_half : confidenceU < (modes : ℝ) / 2 := by
  norm_num [confidenceU, modes]

theorem sqrt_modes : Real.sqrt (modes : ℝ) = 10000 := by
  norm_num [modes]

theorem centre_b_bounds : (163411212 : ℝ) / 100000000 ≤ centre 1 ∧
    centre 1 ≤ 163411214 / 100000000 := by
  have ht := transmission_bounds
  dsimp [centre]
  constructor <;> linarith [ht.1, ht.2]

theorem centre_r_bounds : (11233497 : ℝ) / 10000000 ≤ centre 2 ∧
    centre 2 ≤ 11233498 / 10000000 := by
  have ht := transmission_bounds
  have ht0 := transmission_pos
  change _ ≤ Real.sqrt (2 * transmission) ∧ Real.sqrt (2 * transmission) ≤ _
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [ht.1]
  · apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [ht.2]

theorem halfWidth_nonneg (j : Fin 4) : 0 ≤ halfWidth j := by
  have ht := transmission_pos
  fin_cases j <;> dsimp [halfWidth, centre] <;> positivity

def rectangle : GramRectangle where
  lower := exactLower
  upper := exactUpper
  consistent := by intro j; dsimp [exactLower, exactUpper]; linarith [halfWidth_nonneg j]

theorem centre_mem_rectangle : centre ∈ Set.Icc exactLower exactUpper := by
  constructor <;> intro j <;> dsimp [exactLower, exactUpper] <;> linarith [halfWidth_nonneg j]

def rationalLower : Fin 4 → ℝ := ![1999 / 1000, 1633295 / 1000000,
  1122445 / 1000000, -(904 / 1000000)]
def rationalUpper : Fin 4 → ℝ := ![2001 / 1000, 1634930 / 1000000,
  1124254 / 1000000, 904 / 1000000]

theorem exact_rectangle_enclosed :
    Set.Icc exactLower exactUpper ⊆ Set.Icc rationalLower rationalUpper := by
  have hb := centre_b_bounds
  have hr := centre_r_bounds
  have hw : 5 * Real.sqrt (centre 0 * centre 1 / (modes : ℝ)) ≤ 904 / 1000000 := by
    have hs : Real.sqrt (centre 0 * centre 1 / (modes : ℝ)) ≤ 904 / 5000000 := by
      apply Real.sqrt_le_iff.mpr
      norm_num [centre, modes] at hb ⊢
      nlinarith [hb.2]
    linarith
  intro e he
  have he0 := And.intro (he.1 0) (he.2 0)
  have he1 := And.intro (he.1 1) (he.2 1)
  have he2 := And.intro (he.1 2) (he.2 2)
  have he3 := And.intro (he.1 3) (he.2 3)
  simp only [exactLower, exactUpper, halfWidth, sqrt_modes,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at he0 he1 he2 he3
  change centre 2 - 5 * Real.sqrt (centre 0 * centre 1 / (modes : ℝ)) ≤ e 2 ∧
    e 2 ≤ centre 2 + 5 * Real.sqrt (centre 0 * centre 1 / (modes : ℝ)) at he2
  change centre 3 - 5 * Real.sqrt (centre 0 * centre 1 / (modes : ℝ)) ≤ e 3 ∧
    e 3 ≤ centre 3 + 5 * Real.sqrt (centre 0 * centre 1 / (modes : ℝ)) at he3
  have h0 : centre 0 = 2 := rfl
  have h3 : centre 3 = 0 := rfl
  rw [h0] at he0
  rw [h3] at he3
  constructor <;> intro j <;> fin_cases j <;> dsimp [rationalLower, rationalUpper] <;>
    linarith [hb.1, hb.2, hr.1, hr.2, he0.1, he0.2, he1.1, he1.2,
      he2.1, he2.2, he3.1, he3.2]

theorem kappaMinus_lower : (99840626 : ℝ) / 100000000 ≤ kappaMinus modes confidenceU := by
  have hs : Real.sqrt (2 * confidenceU / (modes : ℝ)) ≤ 159374 / 100000000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [modes, confidenceU]
  dsimp [kappaMinus]
  linarith

theorem kappaPlus_upper : kappaPlus modes confidenceU ≤ (100159501 : ℝ) / 100000000 := by
  have hs : Real.sqrt (2 * confidenceU / (modes : ℝ)) ≤ 159374 / 100000000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [modes, confidenceU]
  dsimp [kappaPlus]
  norm_num [modes, confidenceU] at *
  linarith

end JointHolevoPilot

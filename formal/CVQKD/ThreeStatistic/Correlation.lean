import CVQKD.ThreeStatistic.ConfidenceCore
import CVQKD.ThreeStatistic.CorrelationScalar

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CVQKD.ThreeStatistic
open CVQKD.Parallel.Probability JointHolevoPilot

/-- Scalar projection only; optical comparison vectors are never modified. -/
def realProjection (g : Fin 4 → ℝ) : Fin 4 → ℝ := ![g 0, g 1, g 2, 0]

theorem realProjection_physical {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    realProjection g ∈ physicalParameters := by
  refine ⟨hg.1, hg.2.1, ?_⟩
  have h := hg.2.2
  change 4 * (g 2 ^ 2 + 0 ^ 2) ≤
    (2 * g 0 - 1) * (2 * g 1 - 1) - 1 - |2 * g 0 - 2 * g 1|
  nlinarith [sq_nonneg (g 3)]

@[simp] theorem measured_realProjection (g : Fin 4 → ℝ) :
    measured (realProjection g) = measured g := rfl

theorem realProjection_mem_confidence3 {n : ℕ} {u : ℝ} {lo hi : Fin 3 → ℝ}
    {g : Fin 4 → ℝ} (hg : g ∈ confidenceSet3 n u lo hi) :
    realProjection g ∈ confidenceSet3 n u lo hi := by
  obtain ⟨hp, e, he, hb⟩ := hg
  exact ⟨realProjection_physical hp, e, he, hb⟩

/-- Second unsorted occupation. It need not be the smaller occupation. -/
def occupation2 (g : Fin 4 → ℝ) : ℝ := (scalarD g - 2 * g 0 + 2 * g 1 - 2) / 4

theorem physical_discriminant_bounds {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    2 + |2 * g 0 - 2 * g 1| ≤ scalarD g ∧
      scalarD g ≤ 2 * g 0 + 2 * g 1 - 2 := by
  have ha := hg.1
  have hb := hg.2.1
  have hc := hg.2.2
  have habs := abs_nonneg (2 * g 0 - 2 * g 1)
  have habssq := sq_abs (2 * g 0 - 2 * g 1)
  have hl : (2 + |2 * g 0 - 2 * g 1|) ^ 2 ≤
      (scalarA g + scalarB g) ^ 2 - 4 * scalarZ g := by
    dsimp [scalarA, scalarB, scalarZ]
    nlinarith
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact hl
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · dsimp [scalarA, scalarB, scalarZ]
      nlinarith [sq_nonneg (g 2), sq_nonneg (g 3)]

theorem occupation2_mem {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    occupation2 g ∈ Set.Icc (max 0 (g 1 - g 0)) (g 1 - 1) := by
  have hd := physical_discriminant_bounds hg
  have hp := le_abs_self (2 * g 0 - 2 * g 1)
  have hm := neg_le_abs (2 * g 0 - 2 * g 1)
  dsimp [occupation2]
  exact ⟨max_le (by linarith) (by linarith), by linarith⟩

theorem scalarD_sq {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    scalarD g ^ 2 = (scalarA g + scalarB g) ^ 2 - 4 * scalarZ g := by
  have h := (physical_discriminant_bounds hg).1
  have ha := hg.1
  have hb := hg.2.1
  have hc := hg.2.2
  have hrad : 0 ≤ (scalarA g + scalarB g) ^ 2 - 4 * scalarZ g := by
    dsimp [scalarA, scalarB, scalarZ]
    nlinarith [abs_nonneg (2 * g 0 - 2 * g 1), sq_nonneg (2*g 0-2*g 1)]
  exact Real.sq_sqrt hrad

/-- Exact identity with the production Holevo formula, not a surrogate scalar. -/
theorem scalarHolevo_eq_occupation {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    scalarHolevo g = occupationHolevo (g 0) (g 1) (occupation2 g) / Real.log 2 := by
  have hb : g 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hg.2.1)
  have hd := scalarD_sq hg
  have hx : (scalarConditional g - 1) / 2 =
      (occupation2 g + g 0 - g 1) * (occupation2 g + 1) / g 1 := by
    dsimp [scalarConditional, scalarA, scalarB, scalarZ] at hd ⊢
    unfold occupation2
    rw [show 2 * g 1 - 1 + 1 = 2 * g 1 by ring]
    field_simp
    nlinarith
  rw [scalarHolevo_unsorted]
  unfold covarianceHolevoBits occupationHolevo
  rw [hx]
  have h1 : (((scalarD g + scalarA g - scalarB g) / 2 - 1) / 2) =
      occupation2 g + g 0 - g 1 := by dsimp [occupation2, scalarA, scalarB]; ring
  have h2 : (((scalarD g - scalarA g + scalarB g) / 2 - 1) / 2) =
      occupation2 g := by dsimp [occupation2, scalarA, scalarB]; ring
  rw [h1, h2]

/-- Increasing correlation magnitude decreases both unsorted occupations. -/
theorem occupation2_le_realProjection (g : Fin 4 → ℝ) :
    occupation2 g ≤ occupation2 (realProjection g) := by
  have hd : scalarD g ≤ scalarD (realProjection g) := by
    apply Real.sqrt_le_sqrt
    dsimp [scalarA, scalarB, scalarZ, realProjection]
    nlinarith [sq_nonneg (g 3)]
  dsimp [occupation2, realProjection]
  change (scalarD g - 2*g 0 + 2*g 1 - 2) / 4 ≤
    (scalarD (realProjection g) - 2*g 0 + 2*g 1 - 2) / 4
  linarith

/-- Full physical domain, including zero occupations and pure boundaries. -/
theorem scalarHolevo_le_realProjection {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ scalarHolevo (realProjection g) := by
  have hgr := realProjection_physical hg
  rw [scalarHolevo_eq_occupation hg, scalarHolevo_eq_occupation hgr]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact occupationHolevo_monotone (g 0) (g 1) hg.2.1 (occupation2_mem hg)
    (occupation2_mem hgr) (occupation2_le_realProjection g)

/-- Uniform-bound version avoids all empty-set and real-supremum conventions. -/
theorem uniform_holevo_real_slice_iff (n : ℕ) (u : ℝ) (lo hi : Fin 3 → ℝ) (B : ℝ) :
    (∀ g ∈ confidenceSet3 n u lo hi, scalarHolevo g ≤ B) ↔
      (∀ g ∈ confidenceSet3 n u lo hi, g 3 = 0 → scalarHolevo g ≤ B) := by
  constructor
  · intro h g hg _
    exact h g hg
  · intro h g hg
    exact (scalarHolevo_le_realProjection hg.1).trans
      (h (realProjection g) (realProjection_mem_confidence3 hg) rfl)

end CVQKD.ThreeStatistic

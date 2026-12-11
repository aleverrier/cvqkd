import CVQKD.ThreeStatistic.Correlation

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CVQKD.ThreeStatistic
open CVQKD.Parallel.Probability JointHolevoPilot

/-- Forgetting the two imaginary norm bands preserves the original common witness. -/
theorem confidence4_subset_confidence3 (n : ℕ) (u : ℝ) (lo hi : Fin 4 → ℝ) :
    confidenceSet n u lo hi ⊆ confidenceSet3 n u (measured lo) (measured hi) := by
  rintro g ⟨hp, e, he, hb⟩
  refine ⟨hp, measured e, ?_, ?_⟩
  · constructor <;> intro j <;> fin_cases j
    · exact he.1 0
    · exact he.1 1
    · exact he.1 2
    · exact he.2 0
    · exact he.2 1
    · exact he.2 2
  · intro j
    simpa only [fourForm_measured] using hb (j.castLE (by decide))

/-- Augment the same witness by zero. The two extra bands follow by adding
its energy bands, rather than choosing independent row witnesses. -/
theorem realProjection_mem_confidence4 {n : ℕ} {u : ℝ} {lo hi g : Fin 4 → ℝ}
    (hlo : lo 3 ≤ 0) (hhi : 0 ≤ hi 3)
    (hg : g ∈ confidenceSet3 n u (measured lo) (measured hi)) :
    realProjection g ∈ confidenceSet n u lo hi := by
  obtain ⟨hp, e, he, hb⟩ := hg
  let e4 : Fin 4 → ℝ := ![e 0, e 1, e 2, 0]
  refine ⟨realProjection_physical hp, e4, ?_, ?_⟩
  · constructor <;> intro j <;> fin_cases j
    · exact he.1 0
    · exact he.1 1
    · exact he.1 2
    · exact hlo
    · exact he.2 0
    · exact he.2 1
    · exact he.2 2
    · exact hhi
  · have h0 := hb 0
    have h1 := hb 1
    dsimp [fourForm, measured] at h0 h1
    intro j
    fin_cases j
    · exact hb 0
    · exact hb 1
    · exact hb 2
    · exact hb 3
    all_goals
      dsimp [sixForm, realProjection, e4]
      constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- Exact equality of available uniform Holevo upper bounds, including empty
regions. No attainment, boundedness or supremum convention is assumed. -/
theorem uniform_holevo_old_new_iff (n : ℕ) (u : ℝ) (lo hi : Fin 4 → ℝ)
    (hlo : lo 3 ≤ 0) (hhi : 0 ≤ hi 3) (B : ℝ) :
    (∀ g ∈ confidenceSet n u lo hi, scalarHolevo g ≤ B) ↔
      (∀ g ∈ confidenceSet3 n u (measured lo) (measured hi), scalarHolevo g ≤ B) := by
  constructor
  · intro h g hg
    exact (scalarHolevo_le_realProjection hg.1).trans
      (h (realProjection g) (realProjection_mem_confidence4 hlo hhi hg))
  · intro h g hg
    exact h g (confidence4_subset_confidence3 n u lo hi hg)

/-- Decreasing u narrows the region, keeping one common empirical witness. -/
theorem confidenceSet3_mono_u (n : ℕ) {v u : ℝ} (hvu : v ≤ u) (lo hi : Fin 3 → ℝ) :
    confidenceSet3 n v lo hi ⊆ confidenceSet3 n u lo hi := by
  have hdiv : 2 * v / (n : ℝ) ≤ 2 * u / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have hkm : kappaMinus n u ≤ kappaMinus n v := by
    unfold kappaMinus
    linarith [Real.sqrt_le_sqrt hdiv]
  have hkp : kappaPlus n v ≤ kappaPlus n u := by
    unfold kappaPlus
    have h := div_le_div_of_nonneg_right hvu (Nat.cast_nonneg (α := ℝ) n)
    linarith [Real.sqrt_le_sqrt hdiv]
  rintro g ⟨hp, e, he, hb⟩
  refine ⟨hp, e, he, fun j => ?_⟩
  have hpos : 0 ≤ fourForm j (measured g) := by
    rw [fourForm_measured]
    exact physical_six_nonneg hp _
  exact ⟨(mul_le_mul_of_nonneg_right hkm hpos).trans (hb j).1,
    (hb j).2.trans (mul_le_mul_of_nonneg_right hkp hpos)⟩

end CVQKD.ThreeStatistic

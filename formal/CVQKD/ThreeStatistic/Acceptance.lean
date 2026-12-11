import CVQKD.ThreeStatistic.Confidence
import CVQKD.Integration.ProtocolSecurity

/-! Literal three-coordinate reconstruction test. The finite padding adapter
below is used only to reuse the historical output construction. Its fourth
comparison is proved redundant, for every reconstruction and every record. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace CVQKD.ThreeStatistic
open CVQKD.Invariant CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation

structure Rectangle3 where
  lower : Fin 3 → ℝ
  upper : Fin 3 → ℝ
  consistent : lower ≤ upper

def boxAccepted3 (E : Rectangle3) (n : ℕ) (X Yhat : Outcome n) (bLo bHi D : ℝ) : Prop :=
  E.lower ≤ measured (boxLower n X Yhat bLo D) ∧
    measured (boxUpper n X Yhat bHi D) ≤ E.upper

def certifiedBox3 (n : ℕ) (X Yhat : Outcome n) (bLo bHi D : ℝ) : Set (Fin 3 → ℝ) :=
  Set.Icc (measured (boxLower n X Yhat bLo D)) (measured (boxUpper n X Yhat bHi D))

theorem measured_mono : Monotone measured := by
  intro a b hab j
  fin_cases j <;> exact hab _

theorem boxAccepted3_iff_subset (E : Rectangle3) (n : ℕ) (X Yhat : Outcome n)
    {bLo bHi D : ℝ} (hB : bLo ≤ bHi) (hD : 0 ≤ D) :
    boxAccepted3 E n X Yhat bLo bHi D ↔
      certifiedBox3 n X Yhat bLo bHi D ⊆ Set.Icc E.lower E.upper := by
  rw [certifiedBox3, Set.Icc_subset_Icc_iff
    (measured_mono (boxLower_le_boxUpper n X Yhat hB hD))]
  rfl

theorem empiricalGram3_agreement (n : ℕ) (z : Records n) :
    empiricalGram3 n z = measured (empiricalGram n z.1 z.2) := by
  rw [empiricalGram3, CVQKD.Integration.empiricalGram_agreement]

theorem empiricalGram3_mem_certifiedBox3 {n : ℕ} (hn : 0 < n)
    (X Y Yhat : Outcome n) {bLo bHi D : ℝ}
    (hLo : bLo ≤ ‖Y‖ ^ 2) (hHi : ‖Y‖ ^ 2 ≤ bHi) (hD : ‖Y - Yhat‖ ≤ D) :
    empiricalGram3 n (X,Y) ∈ certifiedBox3 n X Yhat bLo bHi D := by
  have h := empiricalGram_mem_certifiedBox hn X Y Yhat hLo hHi hD
  rw [certifiedBox_eq_Icc] at h
  rw [empiricalGram3_agreement]
  exact ⟨measured_mono h.1, measured_mono h.2⟩

theorem measurableSet_boxAccepted3 (E : Rectangle3) (n : ℕ)
    (Yhat : Outcome n) (bLo bHi D : ℝ) :
    MeasurableSet {X | boxAccepted3 E n X Yhat bLo bHi D} := by
  exact (measurableSet_le measurable_const
    (continuous_measured.comp (continuous_boxLower n Yhat bLo D)).measurable).inter
    (measurableSet_le
      (continuous_measured.comp (continuous_boxUpper n Yhat bHi D)).measurable measurable_const)

theorem empiricalGram3_unitary (n : ℕ) (U : ModeUnitary n) (X Y : Outcome n) :
    empiricalGram3 n (outcomeAction n U X, outcomeAction n U Y) = empiricalGram3 n (X,Y) := by
  simp only [empiricalGram3_agreement, empiricalGram_unitary]

theorem gramAcceptance3_invariant (n : ℕ) (E : Rectangle3) :
    AcceptanceInvariant n (gramAcceptance3 n E.lower E.upper) := by
  intro U p
  change empiricalGram3 n (outcomeAction n U p.1, outcomeAction n U p.2) ∈
    Set.Icc E.lower E.upper ↔ empiricalGram3 n p ∈ Set.Icc E.lower E.upper
  rw [empiricalGram3_unitary]

theorem gramAcceptance3_energy_bound (n : ℕ) (hn : 0 < n) (E : Rectangle3)
    (p : Records n) (hp : p ∈ gramAcceptance3 n E.lower E.upper) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (n : ℝ) * (E.upper 0 + E.upper 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ‖p.1‖ ^ 2 / n ≤ E.upper 0 := hp.2 0
  have hb : ‖p.2‖ ^ 2 / n ≤ E.upper 1 := hp.2 1
  have := (div_le_iff₀ hnR).mp ha
  have := (div_le_iff₀ hnR).mp hb
  nlinarith

/-- Regression: changing only imaginary correlation cannot change this event. -/
theorem acceptance3_equal_statistics (n : ℕ) (lo hi : Fin 3 → ℝ) (z w : Records n)
    (hA : ‖z.1‖ = ‖w.1‖) (hB : ‖z.2‖ = ‖w.2‖)
    (hR : (inner ℂ z.1 z.2).re = (inner ℂ w.1 w.2).re) :
    z ∈ gramAcceptance3 n lo hi ↔ w ∈ gramAcceptance3 n lo hi := by
  have he : empiricalGram3 n z = empiricalGram3 n w := by
    simp [empiricalGram3_agreement, empiricalGram, measured, hA, hB, hR]
  change empiricalGram3 n z ∈ Set.Icc lo hi ↔ empiricalGram3 n w ∈ Set.Icc lo hi
  rw [he]

/-- A deliberately loose finite bound; never used as a confidence enclosure. -/
def Rectangle3.padded (E : Rectangle3) (C : ℝ) (hC : 0 ≤ C) : GramRectangle where
  lower := ![E.lower 0, E.lower 1, E.lower 2, -C]
  upper := ![E.upper 0, E.upper 1, E.upper 2, C]
  consistent := by
    intro j
    fin_cases j
    · exact E.consistent 0
    · exact E.consistent 1
    · exact E.consistent 2
    · change -C ≤ C
      linarith

private theorem norm_le_loose_energy {n : ℕ} (hn : 0 < n) (X : Outcome n)
    {A : ℝ} (hA : ‖X‖ ^ 2 / n ≤ A) : ‖X‖ ≤ (n : ℝ) * A + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (div_le_iff₀ hnR).mp hA
  nlinarith [sq_nonneg (‖X‖ - 1)]

/-- This proves that the padded comparison is redundant whenever the Alice
energy row passes; it imposes no condition on imaginary correlation. -/
theorem imaginary_box_bound {n : ℕ} (hn : 0 < n) (X Yhat : Outcome n)
    {A D S : ℝ} (hA : ‖X‖ ^ 2 / n ≤ A) (hD : 0 ≤ D)
    (hS : ‖Yhat‖ + D ≤ S) :
    |(inner ℂ X Yhat).im / (n : ℝ)| + ‖X‖ * D / n ≤
      ((n : ℝ) * A + 1) * S / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 ≤ S := (add_nonneg (norm_nonneg _) hD).trans hS
  rw [abs_div, abs_of_pos hnR, ← add_div]
  apply div_le_div_of_nonneg_right _ hnR.le
  calc
    _ ≤ ‖X‖ * ‖Yhat‖ + ‖X‖ * D := by
      have h := (Complex.abs_im_le_norm (inner ℂ X Yhat)).trans (norm_inner_le_norm X Yhat)
      linarith
    _ = ‖X‖ * (‖Yhat‖ + D) := by ring
    _ ≤ ‖X‖ * S := mul_le_mul_of_nonneg_left hS (norm_nonneg _)
    _ ≤ ((n : ℝ) * A + 1) * S :=
      mul_le_mul_of_nonneg_right (norm_le_loose_energy hn X hA) hS0

end CVQKD.ThreeStatistic

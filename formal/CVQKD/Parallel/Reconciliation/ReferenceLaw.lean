import CVQKD.Parallel.Reconciliation.ReferenceChannel
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Prod

/-! Probability distributions for the actual finite soft channel. The input
Gaussian is integrated over the actual announcement preimages before the
finite probability distribution is formed. The resulting measure equality
expresses the complete reference-law identity, not only selected cells. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

/-- Actual pair probabilities, integrating every announcement preimage,
normalize because all targets and all finite cells are retained before abort. -/
theorem sum_actualReferenceCells (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : ℝ} (hs : 0 < s) :
    (∑ p : RawTargets n × Announcement n q,
      uniformTargetCellMass n (announce n hn q) s p.1 p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _z : RawTargets n, ((2 : ℝ) ^ (2*n))⁻¹ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [actual_reference_cell, ← Finset.mul_sum, sum_referenceMass n hn q hs, mul_one]
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [rawTargets_card n hn]
      push_cast
      exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))

theorem actualReferenceCell_nonneg (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : ℝ} (hs : 0 < s) (z : RawTargets n) (c : Announcement n q) :
    0 ≤ uniformTargetCellMass n (announce n hn q) s z c := by
  rw [actual_reference_cell]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
    (referenceMass_nonneg n hn q hs c)

/-- The actual finite `(Z,C0)` law: each mass is the Gaussian integral of
its literal quantized announcement preimage times the fresh uniform target
probability. No acceptance or desired product factorization is in this definition. -/
def actualReferencePMF (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (s : ℝ) (hs : 0 < s) : PMF (RawTargets n × Announcement n q) :=
  PMF.ofFintype
    (fun p => ENNReal.ofReal (uniformTargetCellMass n (announce n hn q) s p.1 p.2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun p _ => actualReferenceCell_nonneg n hn q hs p.1 p.2)]
      rw [sum_actualReferenceCells n hn q hs]
      simp)

/-- The normalized finite announcement reference, on its entire output alphabet. -/
def referencePMF (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (s : ℝ) (hs : 0 < s) : PMF (Announcement n q) :=
  PMF.ofFintype (fun c => ENNReal.ofReal (referenceMass n hn q s c))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => referenceMass_nonneg n hn q hs c)]
      rw [sum_referenceMass n hn q hs]
      simp)

@[simp] theorem actualReferencePMF_apply (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (s : ℝ) (hs : 0 < s) (p : RawTargets n × Announcement n q) :
    actualReferencePMF n hn q s hs p =
      ENNReal.ofReal (uniformTargetCellMass n (announce n hn q) s p.1 p.2) := rfl

@[simp] theorem referencePMF_apply (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (s : ℝ) (hs : 0 < s) (c : Announcement n q) :
    referencePMF n hn q s hs c = ENNReal.ofReal (referenceMass n hn q s c) := rfl

/-- Exact finite reference-law measure identity for the actual total channel:
`K(gamma_s) = uniform_Z tensor q_C0^s`, before any acceptance restriction. -/
theorem actual_reference_measure (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (s : ℝ) (hs : 0 < s) :
    (actualReferencePMF n hn q s hs).toMeasure =
      (PMF.uniformOfFintype (RawTargets n)).toMeasure.prod
        (referencePMF n hn q s hs).toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨z,c⟩
  rw [(actualReferencePMF n hn q s hs).toMeasure_apply_singleton _
    (measurableSet_singleton _)]
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [(PMF.uniformOfFintype (RawTargets n)).toMeasure_apply_singleton _
    (measurableSet_singleton _),
    (referencePMF n hn q s hs).toMeasure_apply_singleton _ (measurableSet_singleton _)]
  simp only [actualReferencePMF_apply, referencePMF_apply, actual_reference_cell,
    PMF.uniformOfFintype_apply, rawTargets_card n hn, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

end CVQKD.Parallel.Reconciliation

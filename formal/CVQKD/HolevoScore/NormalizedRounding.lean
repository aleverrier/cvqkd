import CVQKD.HolevoScore.Normalized
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Matrix.Order

/-! The manuscript's symbolic decimal-grid rule is checked before the exact
normalisation quotient is taken. No numerical estimate enters this construction. -/
noncomputable section
open scoped ComplexOrder
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

/-- Upward rounding on a positive grid. -/
def gridCeil (h x : ℝ) : ℝ := h*(⌈x/h⌉ : ℤ)

/-- Nearest rounding, with the tie convention of `Int.round`. -/
def gridNearest (h x : ℝ) : ℝ := h*(round (x/h) : ℤ)

theorem le_gridCeil {h : ℝ} (hh : 0 < h) (x : ℝ) : x ≤ gridCeil h x := by
  have hc := mul_le_mul_of_nonneg_left (Int.le_ceil (x/h)) hh.le
  simpa only [gridCeil,← mul_div_assoc,mul_div_cancel_left₀ _ hh.ne'] using hc

theorem gridNearest_error {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |gridNearest h x-x| ≤ h/2 := by
  have hr := mul_le_mul_of_nonneg_left (abs_sub_round (x/h)) hh.le
  have he : gridNearest h x-x = h*((round (x/h) : ℤ)-x/h) := by
    dsimp [gridNearest]
    field_simp
  rw [he,abs_mul,abs_of_pos hh,abs_sub_comm]
  simpa only [div_eq_mul_inv,one_mul] using hr

/-- Diagonal padding is applied to the weighted Holevo matrix. -/
def Score.gridRound (M : Score) (h : ℝ) : Score where
  mA := gridCeil h M.mA+h
  mB := gridCeil h M.mB+h
  qR := gridNearest h M.qR
  qI := gridNearest h M.qI

theorem Score.gridRound_diagonal_margin (M : Score) {h : ℝ} (hh : 0 < h) :
    h ≤ (M.gridRound h).mA-M.mA ∧ h ≤ (M.gridRound h).mB-M.mB := by
  constructor <;> dsimp [Score.gridRound] <;>
    linarith [le_gridCeil hh M.mA,le_gridCeil hh M.mB]

/-- Both correlation coordinates retain their half-grid errors. -/
theorem Score.gridRound_correlation_error (M : Score) {h : ℝ} (hh : 0 < h) :
    |(M.gridRound h).qR-M.qR| ≤ h/2 ∧ |(M.gridRound h).qI-M.qI| ≤ h/2 :=
  ⟨gridNearest_error hh M.qR,gridNearest_error hh M.qI⟩

/-- Symbolic determinant proof for the full complex Hermitian rounding difference. -/
theorem Score.gridRound_difference_psd (M : Score) {h : ℝ} (hh : 0 < h) :
    ((M.gridRound h).difference M).psd := by
  obtain ⟨hA,hB⟩ := M.gridRound_diagonal_margin hh
  obtain ⟨hR,hI⟩ := M.gridRound_correlation_error hh
  have hR' := abs_le.mp hR
  have hI' := abs_le.mp hI
  have hprod := mul_le_mul hA hB hh.le (le_trans hh.le hA)
  refine ⟨le_trans hh.le hA,le_trans hh.le hB,?_⟩
  change ((M.gridRound h).qR-M.qR)^2+((M.gridRound h).qI-M.qI)^2 ≤
    4*((M.gridRound h).mA-M.mA)*((M.gridRound h).mB-M.mB)
  have hsR : ((M.gridRound h).qR-M.qR)^2 ≤ (h/2)^2 := by
    nlinarith [hR'.1,hR'.2,sq_abs ((M.gridRound h).qR-M.qR)]
  have hsI : ((M.gridRound h).qI-M.qI)^2 ≤ (h/2)^2 := by
    nlinarith [hI'.1,hI'.2,sq_abs ((M.gridRound h).qI-M.qI)]
  nlinarith only [hsR,hsI,hprod,sq_nonneg h]

/-- The manuscript's padded rounding difference is in fact strictly positive definite. -/
theorem Score.gridRound_difference_posDef (M : Score) {h : ℝ} (hh : 0 < h) :
    ((M.gridRound h).difference M).matrix.PosDef := by
  have hp := (Score.psd_iff_matrix_posSemidef _).mp (M.gridRound_difference_psd hh)
  apply hp.posDef_iff_det_ne_zero.mpr
  have hd : 0 < ((M.gridRound h).difference M).matrix.det.re := by
    obtain ⟨hA,hB⟩ := M.gridRound_diagonal_margin hh
    obtain ⟨hR,hI⟩ := M.gridRound_correlation_error hh
    have hR' := abs_le.mp hR
    have hI' := abs_le.mp hI
    have hprod := mul_le_mul hA hB hh.le (le_trans hh.le hA)
    have hsR : ((M.gridRound h).qR-M.qR)^2 ≤ (h/2)^2 := by
      nlinarith [hR'.1,hR'.2,sq_abs ((M.gridRound h).qR-M.qR)]
    have hsI : ((M.gridRound h).qI-M.qI)^2 ≤ (h/2)^2 := by
      nlinarith [hI'.1,hI'.2,sq_abs ((M.gridRound h).qI-M.qI)]
    rw [Score.matrix,covarianceMatrix_det]
    dsimp [Score.difference]
    nlinarith only [hsR,hsI,hprod,sq_pos_of_pos hh]
  intro hz
  rw [hz] at hd
  norm_num at hd

/-- A PSD score stays PSD after the proved weighted-matrix enlargement. -/
theorem Score.gridRound_psd (M : Score) (hM : M.psd) {h : ℝ} (hh : 0 < h) :
    (M.gridRound h).psd := by
  have hd := M.gridRound_difference_psd hh
  apply (Score.psd_iff_matrix_posSemidef _).mpr
  have hsum := ((Score.psd_iff_matrix_posSemidef _).mp hM).add
    ((Score.psd_iff_matrix_posSemidef _).mp hd)
  convert hsum using 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Score.matrix,covarianceMatrix,Score.difference,Matrix.add_apply] <;> ring

/-- Every interior reference obtains a rounded, normalised global witness. -/
theorem grid_normalized_global_affine_majorant {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) {h : ℝ} (hh : 0 < h) (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ gridCeil h (explicitIntercept s)+
      ((explicitGradient s).gridRound h).mB*
        ((explicitGradient s).gridRound h).normalized.value g :=
  normalized_rounded_global_affine_majorant hs _ _ (le_gridCeil hh _)
    ((explicitGradient s).gridRound_difference_psd hh) hg

/-- The weighted threshold is rounded once, before the exact division. -/
def normalizedGridThreshold (h k μ κPlus bRec : ℝ) : ℝ :=
  gridCeil h (k*(μ*κPlus+bRec))/k

theorem normalizedGridThreshold_bound {h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    (μ κPlus bRec : ℝ) : μ*κPlus+bRec ≤ normalizedGridThreshold h k μ κPlus bRec := by
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using le_gridCeil hh (k*(μ*κPlus+bRec))

/-- This is literally the old weighted-grid prescription under change of scale. -/
theorem normalizedGridThreshold_exact {k : ℝ} (hk : 0 < k)
    (h μ κPlus bRec : ℝ) :
    normalizedGridThreshold h k (μ/k) κPlus (bRec/k) = gridCeil h (μ*κPlus+bRec)/k := by
  unfold normalizedGridThreshold
  congr 2
  field_simp

end CVQKD.HolevoScore

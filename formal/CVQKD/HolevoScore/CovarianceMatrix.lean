import CVQKD.HolevoScore.Geometry
import Mathlib.Analysis.Matrix.PosDef

/-! Literal complex Hermitian matrices for the recorded covariance convention.
The off-diagonal covariance is E[conj X * Y]. Both scalar PSD criteria are
identified with Mathlib's actual matrix positivity predicate. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open Matrix
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability

/-- Σ(g) has upper off-diagonal r+it and lower off-diagonal r-it. -/
def covarianceMatrix (g : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(g 0 : ℂ), ⟨g 2, g 3⟩; ⟨g 2, -g 3⟩, (g 1 : ℂ)]

/-- qR and qI are twice the real and imaginary upper matrix entry. -/
def Score.matrix (M : Score) : Matrix (Fin 2) (Fin 2) ℂ :=
  covarianceMatrix ![M.mA, M.mB, M.qR / 2, M.qI / 2]

theorem covarianceMatrix_isHermitian (g : Fin 4 → ℝ) :
    (covarianceMatrix g).IsHermitian := by
  change (covarianceMatrix g).conjTranspose = covarianceMatrix g
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [covarianceMatrix, Matrix.conjTranspose_apply]

theorem Score.matrix_isHermitian (M : Score) : M.matrix.IsHermitian :=
  covarianceMatrix_isHermitian _

/-- Two Hermitian eigenvalues are nonnegative iff their sum and product are. -/
theorem hermitian_two_posSemidef_iff_trace_det {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) : A.PosSemidef ↔ 0 ≤ A.trace.re ∧ 0 ≤ A.det.re := by
  have ht : A.trace.re = hA.eigenvalues 0 + hA.eigenvalues 1 := by
    rw [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp
  have hd : A.det.re = hA.eigenvalues 0 * hA.eigenvalues 1 := by
    rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    norm_cast
  rw [hA.posSemidef_iff_eigenvalues_nonneg, ht, hd]
  constructor
  · intro h
    exact ⟨add_nonneg (h 0) (h 1), mul_nonneg (h 0) (h 1)⟩
  · rintro ⟨hs, hp⟩
    have he : 0 ≤ hA.eigenvalues 0 ∧ 0 ≤ hA.eigenvalues 1 := by
      rcases mul_nonneg_iff.mp hp with h | h
      · exact h
      · constructor <;> linarith [h.1, h.2]
    intro i
    fin_cases i <;> tauto

theorem covarianceMatrix_trace (g : Fin 4 → ℝ) :
    (covarianceMatrix g).trace.re = g 0 + g 1 := by
  simp [covarianceMatrix, Matrix.trace, Fin.sum_univ_two]

theorem covarianceMatrix_det (g : Fin 4 → ℝ) :
    (covarianceMatrix g).det.re = g 0 * g 1 - (g 2 ^ 2 + g 3 ^ 2) := by
  simp [covarianceMatrix, Matrix.det_fin_two, Complex.mul_re]
  ring

/-- Full 2×2 complex PSD criterion, including zero diagonal/rank deficient cases. -/
theorem covarianceMatrix_posSemidef_iff (g : Fin 4 → ℝ) :
    (covarianceMatrix g).PosSemidef ↔
      0 ≤ g 0 ∧ 0 ≤ g 1 ∧ g 2 ^ 2 + g 3 ^ 2 ≤ g 0 * g 1 := by
  constructor
  · intro h
    have h0 := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))).1
    have h1 := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 1))).1
    have hd := (hermitian_two_posSemidef_iff_trace_det (covarianceMatrix_isHermitian g)).mp h |>.2
    rw [covarianceMatrix_det] at hd
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, hd⟩
    apply (hermitian_two_posSemidef_iff_trace_det (covarianceMatrix_isHermitian g)).mpr
    rw [covarianceMatrix_trace, covarianceMatrix_det]
    exact ⟨add_nonneg h0 h1, sub_nonneg.mpr hd⟩

/-- The scalar score positivity predicate is exactly actual Hermitian matrix PSD. -/
theorem Score.psd_iff_matrix_posSemidef (M : Score) : M.psd ↔ M.matrix.PosSemidef := by
  rw [Score.matrix, covarianceMatrix_posSemidef_iff]
  dsimp [Score.psd]
  constructor
  · rintro ⟨h0, h1, hd⟩
    exact ⟨h0, h1, by nlinarith⟩
  · rintro ⟨h0, h1, hd⟩
    exact ⟨h0, h1, by nlinarith⟩

/-- Exact trace pairing: the imaginary coordinate has the same positive sign as
qI in Score.value, since the off-diagonal product is d*conj(r+it). -/
theorem Score.real_trace_matrix_mul_covariance (M : Score) (g : Fin 4 → ℝ) :
    (M.matrix * covarianceMatrix g).trace.re = M.value g := by
  simp [Score.matrix, covarianceMatrix, Matrix.trace,
    Fin.sum_univ_two, Complex.mul_re, Score.value]
  ring

def aliceVacuumMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
def bobVacuumMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

theorem covarianceMatrix_sub_aliceVacuum (g : Fin 4 → ℝ) :
    covarianceMatrix g - aliceVacuumMatrix = covarianceMatrix ![g 0 - 1, g 1, g 2, g 3] := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [covarianceMatrix, aliceVacuumMatrix, Matrix.sub_apply, Matrix.diagonal]

theorem covarianceMatrix_sub_bobVacuum (g : Fin 4 → ℝ) :
    covarianceMatrix g - bobVacuumMatrix = covarianceMatrix ![g 0, g 1 - 1, g 2, g 3] := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [covarianceMatrix, bobVacuumMatrix, Matrix.sub_apply, Matrix.diagonal]

/-- The unchanged scalar physical domain is exactly both vacuum-defect PSD tests. -/
theorem physical_iff_covarianceMatrix_vacuum_psd (g : Fin 4 → ℝ) :
    g ∈ physicalParameters ↔
      (covarianceMatrix g - aliceVacuumMatrix).PosSemidef ∧
      (covarianceMatrix g - bobVacuumMatrix).PosSemidef := by
  rw [physical_iff_two_determinants, covarianceMatrix_sub_aliceVacuum,
    covarianceMatrix_sub_bobVacuum, covarianceMatrix_posSemidef_iff,
    covarianceMatrix_posSemidef_iff]
  dsimp
  constructor
  · rintro ⟨h0, h1, hd0, hd1⟩
    exact ⟨⟨by linarith, by linarith, hd0⟩, ⟨by linarith, by linarith, hd1⟩⟩
  · rintro ⟨⟨h0, _, hd0⟩, ⟨_, h1, hd1⟩⟩
    exact ⟨by linarith, by linarith, hd0, hd1⟩

end CVQKD.HolevoScore

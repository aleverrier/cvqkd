import CVQKD.HolevoScore.Geometry
import CVQKD.Parallel.Probability.GaussianCopies
import CVQKD.Parallel.Probability.Confidence

/-! Exact triangular factorization of every nonzero positive score. The
imaginary coefficient has the sign dictated by E[conj X * Y]. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability CVQKD.Components CVQKD.VirtualSymmetry
  CVQKD.Heterodyne CVQKD.Fock

def Score.factor (M : Score) : ℂ :=
  ⟨M.qR / (2*M.mA), -M.qI / (2*M.mA)⟩

def Score.residue (M : Score) : ℝ := M.mB - M.mA * ‖M.factor‖^2

theorem Score.factor_coefficients (M : Score) (hM : M.psd) :
    2*M.mA*M.factor.re=M.qR ∧ -2*M.mA*M.factor.im=M.qI := by
  by_cases ha : M.mA=0
  · have hq := hM.2.2
    rw [ha] at hq
    have hr : M.qR=0 := by nlinarith [sq_nonneg M.qI]
    have hi : M.qI=0 := by nlinarith [sq_nonneg M.qR]
    simp [ha, hr, hi]
  · simp only [Score.factor]
    constructor <;> field_simp

theorem Score.residue_nonneg (M : Score) (hM : M.psd) : 0 ≤ M.residue := by
  by_cases ha : M.mA=0
  · simpa [Score.residue, ha] using hM.2.1
  · have hap : 0 < M.mA := lt_of_le_of_ne hM.1 (Ne.symm ha)
    have hid : M.residue = (4*M.mA*M.mB-M.qR^2-M.qI^2)/(4*M.mA) := by
      simp only [Score.residue, Score.factor, Complex.sq_norm, Complex.normSq_mk]
      field_simp
      ring
    rw [hid]
    exact div_nonneg (by linarith [hM.2.2]) (by positivity)

theorem Score.factor_nonzero (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB) :
    0 < M.mA + M.residue := by
  by_cases ha : M.mA=0
  · simpa [Score.residue, ha] using hne
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hM.1 (Ne.symm ha)) (M.residue_nonneg hM)

theorem Score.mean_factorization (M : Score) (hM : M.psd) (Λ : ParameterMatrix) :
    M.value (componentParameters Λ) =
      M.mA * gaussianLinearVariance Λ M.factor + M.residue * bobVariance Λ := by
  obtain ⟨hr,hi⟩ := M.factor_coefficients hM
  dsimp only [Score.value, componentParameters, gaussianLinearVariance, Score.residue]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.mul_re]
  rw [← hr, ← hi]
  ring

theorem Score.mean_pos (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef) :
    0 < M.value (componentParameters Λ) := by
  rw [M.mean_factorization hM]
  have hv := gaussianLinearVariance_pos Λ hΛ M.factor
  have hb : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hr := M.residue_nonneg hM
  have hn := M.factor_nonzero hM hne
  rcases lt_or_eq_of_le hM.1 with ha|ha
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hv) (mul_nonneg hr hb.le)
  · rw [← ha, zero_mul, zero_add]
    exact mul_pos (by linarith) hb

theorem norm_add_smul_sq (n : ℕ) (z : Records n) (b : ℂ) :
    ‖z.1+b • z.2‖^2 = ‖z.1‖^2+‖b‖^2*‖z.2‖^2+
      2*(b*∑ i : Fin n, conj (z.1 i)*z.2 i).re := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, inner_smul_right, PiLp.inner_apply]
  simp only [RCLike.inner_apply', RCLike.re_eq_complex_re]
  ring

theorem Score.empirical_factorization (M : Score) (hM : M.psd) (n : ℕ) (z : Records n) :
    M.value (empiricalGram n z) =
      (M.mA*‖z.1+M.factor • z.2‖^2+M.residue*‖z.2‖^2)/(n : ℝ) := by
  obtain ⟨hr,hi⟩ := M.factor_coefficients hM
  rw [norm_add_smul_sq]
  simp only [Score.value, empiricalGram, Score.residue, Complex.mul_re,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hr' := congrArg (fun v : ℝ => v * (∑ i : Fin n, conj (z.1 i)*z.2 i).re) hr
  have hi' := congrArg (fun v : ℝ => v * (∑ i : Fin n, conj (z.1 i)*z.2 i).im) hi
  have he : M.mA*‖z.1‖^2+M.mB*‖z.2‖^2+
      M.qR*(∑ i : Fin n, conj (z.1 i)*z.2 i).re+
      M.qI*(∑ i : Fin n, conj (z.1 i)*z.2 i).im =
      M.mA*(‖z.1‖^2+‖M.factor‖^2*‖z.2‖^2+
        2*(M.factor.re*(∑ i : Fin n, conj (z.1 i)*z.2 i).re-
          M.factor.im*(∑ i : Fin n, conj (z.1 i)*z.2 i).im))+
      (M.mB-M.mA*‖M.factor‖^2)*‖z.2‖^2 := by nlinarith only [hr',hi']
  rw [← he]
  ring

theorem empiricalGram_eq_reconciliation (n : ℕ) (z : Records n) :
    empiricalGram n z = CVQKD.Parallel.Reconciliation.empiricalGram n z.1 z.2 := by
  simp only [empiricalGram, CVQKD.Parallel.Reconciliation.empiricalGram,
    PiLp.inner_apply, RCLike.inner_apply']

end CVQKD.HolevoScore

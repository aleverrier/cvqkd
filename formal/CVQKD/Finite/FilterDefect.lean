import CVQKD.Finite.Contraction
import QuantumInfo.ForMathlib.HermitianMat.Inner
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! The local filter estimate for domination transfer. Square-root monotonicity
and positivity of the Hermitian trace pairing are imported proved results. -/

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD

/-- The square-root perturbation trace is controlled by the positive defect trace. -/
theorem sqrt_trace_error_le {n : Type*} [Fintype n] [DecidableEq n]
    {A S : Matrix n n ℂ} (hA : 0 ≤ A) (hAS : A ≤ S) :
    (Matrix.trace ((CFC.sqrt S - CFC.sqrt A) ^ 2)).re ≤ (Matrix.trace (S - A)).re := by
  let U : HermitianMat n ℂ := ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).isSelfAdjoint⟩
  let V : HermitianMat n ℂ := ⟨CFC.sqrt S, (CFC.sqrt_nonneg S).isSelfAdjoint⟩
  have hU : 0 ≤ U := by
    exact (HermitianMat.zero_le_iff).mpr (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
  have hUV : U ≤ V := CFC.sqrt_le_sqrt A S hAS
  have hp := HermitianMat.inner_mono hU hUV
  change (Matrix.trace (CFC.sqrt A * CFC.sqrt A)).re ≤
    (Matrix.trace (CFC.sqrt A * CFC.sqrt S)).re at hp
  rw [CFC.sqrt_mul_sqrt_self A hA] at hp
  have hc := congrArg Complex.re (Matrix.trace_mul_comm (CFC.sqrt S) (CFC.sqrt A))
  simp only [pow_two, sub_mul, mul_sub, CFC.sqrt_mul_sqrt_self A hA,
    CFC.sqrt_mul_sqrt_self S (hA.trans hAS), Matrix.trace_sub, Complex.sub_re]
  linarith

/-- A square-root factor satisfies the local filter error trace estimate. -/
theorem sqrt_factor_error_trace_le {n : Type*} [Fintype n] [DecidableEq n]
    {A S L : Matrix n n ℂ} (hA : 0 ≤ A) (hAS : A ≤ S)
    (hL : L * CFC.sqrt S = CFC.sqrt A) :
    (Matrix.trace ((1 - L) * S * star (1 - L))).re ≤ (Matrix.trace (S - A)).re := by
  rw [sqrt_factor_error_congruence (hA.trans hAS) hL]
  exact sqrt_trace_error_le hA hAS

/-- A singularity-safe filter with contraction, exact domination and defect estimate. -/
theorem exists_filter_of_le {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) :
    ∃ L : Matrix n n ℂ, star L * L ≤ 1 ∧ L * S * star L = A ∧
      (Matrix.trace ((1 - L) * S * star (1 - L))).re ≤ (Matrix.trace (S - A)).re := by
  obtain ⟨L, hcon, hsqrt⟩ := exists_sqrt_contraction A S hA hAS
  exact ⟨L, hcon, sqrt_factor_congruence hA (hA.trans hAS) hsqrt,
    sqrt_factor_error_trace_le hA hAS hsqrt⟩

end CVQKD

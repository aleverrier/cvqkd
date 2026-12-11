import CVQKD.Finite.Disturbance

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace CVQKD.Continuous
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unnormalised finite estimate retaining the local mass, which may exceed one. -/
theorem one_minus_mul_traceNorm_le_mass {ω T : Matrix n n ℂ} (hω : ω.PosSemidef) :
    ((1 - T) * ω).traceNorm ≤
      Real.sqrt ((1 - T) * ω * star (1 - T)).trace.re * Real.sqrt ω.trace.re := by
  let M := (1 - T) * CFC.sqrt ω
  have hsqrt : (CFC.sqrt ω)ᴴ = CFC.sqrt ω :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ω)).1
  have hM : (Mᴴ * M).trace.re = ((1 - T) * ω * star (1 - T)).trace.re := by
    apply congrArg Complex.re
    rw [Matrix.trace_mul_comm]
    congr 1
    dsimp [M]
    rw [Matrix.conjTranspose_mul, hsqrt]
    simp only [mul_assoc]
    rw [← mul_assoc (CFC.sqrt ω) (CFC.sqrt ω), CFC.sqrt_mul_sqrt_self ω hω.nonneg]
    rw [Matrix.star_eq_conjTranspose]
  have hholder := Finite.traceNorm_mul_le_sqrt_trace M (CFC.sqrt ω)
  have he : M * CFC.sqrt ω = (1 - T) * ω := by
    dsimp [M]
    rw [mul_assoc, CFC.sqrt_mul_sqrt_self ω hω.nonneg]
  rwa [he, hM, hsqrt, CFC.sqrt_mul_sqrt_self ω hω.nonneg] at hholder

/-- Pointwise disturbance depends on local mass; no pointwise subnormalisation. -/
theorem filter_disturbance_le_mass {ω T : Matrix n n ℂ} (hω : ω.PosSemidef)
    (hT : star T * T ≤ 1) :
    (ω - T * ω * star T).traceNorm ≤
      2 * (Real.sqrt ((1 - T) * ω * star (1 - T)).trace.re * Real.sqrt ω.trace.re) :=
  (Finite.filter_disturbance_le_twice hω hT).trans
    (mul_le_mul_of_nonneg_left (one_minus_mul_traceNorm_le_mass hω) (by norm_num))
end CVQKD.Continuous

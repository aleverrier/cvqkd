import CVQKD.Finite.NormBridges
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Disturbance of a positive subnormalised state under a contractive filter.
Uses Physlib trace norm triangle, ideal bounds and conjugate-transpose invariance,
and the checked Schatten-Hoelder conversion in NormBridges. -/

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator
namespace CVQKD.Finite

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Convert the order formulation of contractivity to the operator norm. -/
theorem opNorm_le_one_of_star_mul_le_one {T : Matrix n n ℂ} (hT : star T * T ≤ 1) :
    ‖T‖ ≤ 1 := by
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg (star T * T)).mpr hT
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg T]

/-- A contractive filter cannot increase the unnormalised trace of a positive state. -/
theorem filter_trace_le {ω T : Matrix n n ℂ} (hω : ω.PosSemidef)
    (hT : star T * T ≤ 1) :
    (T * ω * star T).trace.re ≤ ω.trace.re := by
  have hnT := opNorm_le_one_of_star_mul_le_one hT
  have hs : ‖star T‖ ≤ 1 := by simpa only [norm_star] using hnT
  have h := Matrix.traceNorm_sandwich_le (M := ω) hnT hs
  have hωtr : ω.traceNorm = ω.trace.re := by
    simpa using congrArg Complex.re hω.traceNorm_eq_trace
  have hTωtr : (T * ω * star T).traceNorm = (T * ω * star T).trace.re := by
    simpa [Matrix.star_eq_conjTranspose] using
      congrArg Complex.re (hω.mul_mul_conjTranspose_same T).traceNorm_eq_trace
  simpa only [hωtr, hTωtr] using h

/-- The algebraic disturbance bound for a contractive filter. -/
theorem filter_disturbance_le_twice {ω T : Matrix n n ℂ} (hω : ω.PosSemidef)
    (hT : star T * T ≤ 1) :
    (ω - T * ω * star T).traceNorm ≤ 2 * ((1 - T) * ω).traceNorm := by
  have hnT := opNorm_le_one_of_star_mul_le_one hT
  let D := (1 - T) * ω
  have hωstar : star ω = ω := hω.nonneg.isSelfAdjoint.star_eq
  have he : ω - T * ω * star T = D + T * star D := by
    dsimp [D]
    simp only [star_mul, star_sub, hωstar, sub_mul, mul_sub,
      one_mul, ← mul_assoc]
    exact (sub_add_sub_cancel ω (T * ω) (T * ω * star T)).symm
  have hDstar : (star D).traceNorm = D.traceNorm := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.traceNorm_conjTranspose D
  calc
    (ω - T * ω * star T).traceNorm = (D + T * star D).traceNorm := by rw [he]
    _ ≤ D.traceNorm + (T * star D).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ D.traceNorm + ‖T‖ * (star D).traceNorm :=
      add_le_add le_rfl (Matrix.traceNorm_mul_le_opNorm_traceNorm T (star D))
    _ ≤ D.traceNorm + D.traceNorm := by
      rw [hDstar]
      exact add_le_add le_rfl (by simpa using
        mul_le_mul_of_nonneg_right hnT (Matrix.traceNorm_nonneg D))
    _ = 2 * D.traceNorm := by ring

/-- The one-sided error is controlled by its positive quadratic error trace. -/
theorem one_minus_mul_traceNorm_le {ω T : Matrix n n ℂ} (hω : ω.PosSemidef)
    (htr : ω.trace.re ≤ 1) :
    ((1 - T) * ω).traceNorm ≤
      Real.sqrt ((1 - T) * ω * star (1 - T)).trace.re := by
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
  have hholder := traceNorm_mul_le_sqrt_trace M (CFC.sqrt ω)
  have he : M * CFC.sqrt ω = (1 - T) * ω := by
    dsimp [M]
    rw [mul_assoc, CFC.sqrt_mul_sqrt_self ω hω.nonneg]
  rw [he, hM, hsqrt, CFC.sqrt_mul_sqrt_self ω hω.nonneg] at hholder
  have hroot : Real.sqrt ω.trace.re ≤ 1 := by
    calc
      Real.sqrt ω.trace.re ≤ Real.sqrt 1 := Real.sqrt_le_sqrt htr
      _ = 1 := Real.sqrt_one
  exact hholder.trans (by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hroot
        (Real.sqrt_nonneg (((1 - T) * ω * star (1 - T)).trace.re))))

/-- A subnormalised positive state obeys the full-system contraction disturbance bound. -/
theorem filter_disturbance_le {ω T : Matrix n n ℂ} (hω : ω.PosSemidef)
    (htr : ω.trace.re ≤ 1) (hT : star T * T ≤ 1) :
    (ω - T * ω * star T).traceNorm ≤
      2 * Real.sqrt ((1 - T) * ω * star (1 - T)).trace.re := by
  exact (filter_disturbance_le_twice hω hT).trans
    (mul_le_mul_of_nonneg_left (one_minus_mul_traceNorm_le hω htr) (by norm_num))

end CVQKD.Finite

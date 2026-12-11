import CVQKD.Finite.PartialTrace
import Mathlib.Analysis.Matrix.Order
import CVQKD.Finite.Defect

/-!
Arbitrary-label dephasing for the finite-classical domination-transfer corollary.
No normalisation of input matrices or label type is assumed. The matrix witness
transformation preserves the full extension and unhalved trace-norm bound.
-/

open scoped Matrix MatrixOrder ComplexOrder
open Classical

namespace CVQKD.Finite

variable {n Y : Type*}

/-- Delete precisely the entries between distinct label blocks. -/
noncomputable def dephase (label : n → Y) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => if label i = label j then M i j else 0

theorem dephase_apply (label : n → Y) (M : Matrix n n ℂ) (i j : n) :
    dephase label M i j = if label i = label j then M i j else 0 := by
  classical
  rfl

theorem dephase_blocks (label : n → Y) (M : Matrix n n ℂ) :
    ∀ i j, label i ≠ label j → dephase label M i j = 0 := by
  classical
  intro i j hij
  simp [dephase, hij]

theorem dephase_fixed (label : n → Y) (M : Matrix n n ℂ)
    (hM : ∀ i j, label i ≠ label j → M i j = 0) : dephase label M = M := by
  classical
  ext i j
  by_cases h : label i = label j <;> simp [dephase, h, hM i j]

@[simp] theorem dephase_trace [Fintype n] (label : n → Y) (M : Matrix n n ℂ) :
    (dephase label M).trace = M.trace := by
  classical
  simp [Matrix.trace, dephase]

@[simp] theorem dephase_sub (label : n → Y) (M N : Matrix n n ℂ) :
    dephase label (M - N) = dephase label M - dephase label N := by
  classical
  ext i j
  by_cases h : label i = label j <;> simp [dephase, h]

@[simp] theorem dephase_smul (label : n → Y) (c : ℝ) (M : Matrix n n ℂ) :
    dephase label (c • M) = c • dephase label M := by
  classical
  ext i j
  by_cases h : label i = label j <;> simp [dephase, h]

private noncomputable def blockProjector (label : n → Y) (y : Y) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => if label i = y then 1 else 0)

private theorem blockProjector_adjoint (label : n → Y) (y : Y) :
    (blockProjector label y)ᴴ = blockProjector label y := by
  classical
  ext i j
  simp [blockProjector, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

variable [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem dephase_eq_sum (label : n → Y) (M : Matrix n n ℂ) :
    dephase label M =
      ∑ y ∈ Finset.univ.image label,
        blockProjector label y * M * (blockProjector label y)ᴴ := by
  classical
  ext i j
  simp only [Matrix.sum_apply, blockProjector]
  rw [Finset.sum_eq_single (label i)]
  · by_cases hij : label i = label j <;> simp [dephase, hij, eq_comm]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

omit [DecidableEq n] in
theorem dephase_posSemidef (label : n → Y) {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : (dephase label M).PosSemidef := by
  classical
  rw [dephase_eq_sum]
  exact Matrix.posSemidef_sum _ (fun y _ =>
    hM.mul_mul_conjTranspose_same (blockProjector label y))

omit [DecidableEq n] in
theorem dephase_mono (label : n → Y) {M N : Matrix n n ℂ}
    (hMN : M ≤ N) : dephase label M ≤ dephase label N := by
  rw [← sub_nonneg, ← dephase_sub, Matrix.nonneg_iff_posSemidef]
  exact dephase_posSemidef label (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hMN))

theorem partialTraceX_dephase {X Q : Type*} [Fintype X] [Fintype Q]
    [DecidableEq X] [DecidableEq Q] (label : Q → Y)
    (M : Matrix (X × Q) (X × Q) ℂ) :
    partialTraceX (dephase (fun xq : X × Q => label xq.2) M) =
      dephase label (partialTraceX M) := by
  classical
  ext q r
  by_cases h : label q = label r <;> simp [partialTraceX, dephase, h]

omit [DecidableEq n] in
theorem dephase_traceNorm_of_posSemidef (label : n → Y) {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : (dephase label M).traceNorm = M.trace.re := by
  have h := congrArg Complex.re (dephase_posSemidef label hM).traceNorm_eq_trace
  simpa using h

/-- Dephasing contracts the unhalved trace norm of every Hermitian input. -/
theorem dephase_traceNorm_le (label : n → Y) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : (dephase label M).traceNorm ≤ M.traceNorm := by
  let A : HermitianMat n ℂ := ⟨M, hM⟩
  have hsplit : A⁺.mat - A⁻.mat = M := by
    exact congrArg HermitianMat.mat (HermitianMat.posPart_add_negPart A)
  have hpos : A⁺.mat.PosSemidef :=
    HermitianMat.zero_le_iff.mp (HermitianMat.posPart_nonneg A)
  have hneg : A⁻.mat.PosSemidef :=
    HermitianMat.zero_le_iff.mp (HermitianMat.negPart_nonneg A)
  calc
    (dephase label M).traceNorm =
        (dephase label A⁺.mat - dephase label A⁻.mat).traceNorm := by
      rw [← dephase_sub, hsplit]
    _ ≤ (dephase label A⁺.mat).traceNorm + (dephase label A⁻.mat).traceNorm := by
      simpa [sub_eq_add_neg] using
        Matrix.traceNorm_add_le (dephase label A⁺.mat) (-dephase label A⁻.mat)
    _ = A⁺.trace + A⁻.trace := by
      rw [dephase_traceNorm_of_posSemidef label hpos,
        dephase_traceNorm_of_posSemidef label hneg,
        HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
      rfl
    _ = M.traceNorm := (traceNorm_eq_trace_posPart_add_trace_negPart A).symm

/-- An existing quantum witness can be dephased without worsening any conclusion.
The shared label blocks are required only for the original state and final bound.
The label type itself need not be finite, since the finite basis has finite image. -/
theorem dephase_domination_witness {X Q : Type*} [Fintype X] [Fintype Q]
    [DecidableEq X] [DecidableEq Q] (label : Q → Y)
    (ω M : Matrix (X × Q) (X × Q) ℂ) (B : Matrix Q Q ℂ) (c ε : ℝ)
    (hω : ω.IsHermitian) (hM : M.PosSemidef) (hmass : M.trace.re ≤ 1)
    (hbound : partialTraceX M ≤ c • B) (hdist : (ω - M).traceNorm ≤ ε)
    (hωblocks : ∀ i j : X × Q, label i.2 ≠ label j.2 → ω i j = 0)
    (hBblocks : ∀ q r, label q ≠ label r → B q r = 0) :
    let M' := dephase (fun xq : X × Q => label xq.2) M
    M'.PosSemidef ∧ M'.trace.re ≤ 1 ∧ partialTraceX M' ≤ c • B ∧
      (ω - M').traceNorm ≤ ε ∧
      ∀ i j : X × Q, label i.2 ≠ label j.2 → M' i j = 0 := by
  dsimp only
  refine ⟨dephase_posSemidef _ hM, ?_, ?_, ?_, dephase_blocks _ _⟩
  · simpa using hmass
  · rw [partialTraceX_dephase]
    calc
      dephase label (partialTraceX M) ≤ dephase label (c • B) :=
        dephase_mono label hbound
      _ = c • B := by rw [dephase_smul, dephase_fixed label B hBblocks]
  · have hfixed := dephase_fixed (fun xq : X × Q => label xq.2) ω hωblocks
    calc
      (ω - dephase (fun xq : X × Q => label xq.2) M).traceNorm =
          (dephase (fun xq : X × Q => label xq.2) (ω - M)).traceNorm := by
        rw [dephase_sub, hfixed]
      _ ≤ (ω - M).traceNorm := dephase_traceNorm_le _ (hω.sub hM.isHermitian)
      _ ≤ ε := hdist

end CVQKD.Finite

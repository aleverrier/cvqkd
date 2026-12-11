import CVQKD.Finite.State
import CVQKD.Finite.Defect
import CVQKD.Finite.FilterDefect
import CVQKD.Finite.Ancilla
import CVQKD.Finite.Disturbance
import CVQKD.Finite.Classical

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix

namespace CVQKD

/-- Extension-preserving domination transfer, with arbitrary finite quantum ancilla.
The trace norm is Tr sqrt(M†M), with no half factor. References need not have unit trace. -/
theorem dominationTransfer
    (X Q : Type*) [Fintype X] [Fintype Q] [DecidableEq X] [DecidableEq Q]
    (ω : Matrix (X × Q) (X × Q) ℂ)
    (θ θtilde B : Matrix Q Q ℂ) (c δ : ℝ)
    (hc : 0 ≤ c) (_hδ : 0 ≤ δ) (hω : Subnormalised ω)
    (hθ : θ.PosSemidef) (hθtilde : θtilde.PosSemidef) (hB : B.PosSemidef)
    (hωθ : partialTraceX ω ≤ c • θ)
    (hclose : (θ - θtilde).traceNorm ≤ δ) (hθB : θtilde ≤ B) :
    ∃ ωtilde : Matrix (X × Q) (X × Q) ℂ,
      Subnormalised ωtilde ∧ partialTraceX ωtilde ≤ c • B ∧
      (ω - ωtilde).traceNorm ≤ 2 * Real.sqrt (c * δ) := by
  let W : HermitianMat Q ℂ := ⟨ω.traceLeft, hω.1.traceLeft.isHermitian⟩
  let BH : HermitianMat Q ℂ := ⟨B, hB.isHermitian⟩
  let D : HermitianMat Q ℂ := c • BH
  let E : HermitianMat Q ℂ := (W - D)⁺
  let S : HermitianMat Q ℂ := D + E
  have hdom := Finite.defect_envelope_dominates W D
  have hWS : ω.traceLeft ≤ S.mat := hdom.1
  have hDS : D.mat ≤ S.mat := hdom.2
  have hD : 0 ≤ D.mat := by
    exact smul_nonneg hc (Matrix.nonneg_iff_posSemidef.mpr hB)
  have htrE : E.trace ≤ c * δ := by
    exact Finite.defect_trace_le W ⟨θ, hθ.isHermitian⟩
      ⟨θtilde, hθtilde.isHermitian⟩ BH c δ hc hωθ hθB hclose
  obtain ⟨L, hL, hLS, herr⟩ := exists_filter_of_le D.mat S.mat hD hDS
  let T : Matrix (X × Q) (X × Q) ℂ := (1 : Matrix X X ℂ) ⊗ₖ L
  have hT : Tᴴ * T ≤ 1 := Finite.local_filter_contraction L hL
  refine ⟨T * ω * Tᴴ, ⟨hω.1.mul_mul_conjTranspose_same T, ?_⟩, ?_, ?_⟩
  · exact (Finite.filter_trace_le hω.1 hT).trans hω.2
  · change (T * ω * Tᴴ).traceLeft ≤ c • B
    rw [Finite.traceLeft_local_filter]
    exact (star_right_conjugate_le_conjugate hWS L).trans_eq hLS
  · have herrω : (((1 - T) * ω * (1 - T)ᴴ).trace).re ≤ c * δ := by
      rw [Finite.trace_local_error]
      have hm := Matrix.PosSemidef.trace_mono (star_right_conjugate_le_conjugate hWS (1 - L))
      have hmre := (RCLike.le_iff_re_im.mp hm).1
      have hSE : (Matrix.trace (S.mat - D.mat)).re = E.trace := by
        change (Matrix.trace ((D + E).mat - D.mat)).re = E.trace
        simp only [HermitianMat.mat_add, add_sub_cancel_left]
        rfl
      exact (hmre.trans herr).trans (hSE ▸ htrE)
    exact (Finite.filter_disturbance_le hω.1 hω.2 hT).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt herrω) (by norm_num))

/-- Finite-classical corollary obtained by dephasing the quantum witness.
Only the original joint state and final bound must share the specified blocks. -/
theorem classicalDominationTransfer
    (X Q Y : Type*) [Fintype X] [Fintype Q] [DecidableEq X] [DecidableEq Q]
    (label : Q → Y) (ω : Matrix (X × Q) (X × Q) ℂ)
    (θ θtilde B : Matrix Q Q ℂ) (c δ : ℝ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hω : Subnormalised ω)
    (hθ : θ.PosSemidef) (hθtilde : θtilde.PosSemidef) (hB : B.PosSemidef)
    (hωθ : partialTraceX ω ≤ c • θ)
    (hclose : (θ - θtilde).traceNorm ≤ δ) (hθB : θtilde ≤ B)
    (hωblocks : BlockDiagonalOn (fun xq : X × Q => label xq.2) ω)
    (hBblocks : BlockDiagonalOn label B) :
    ∃ ωtilde : Matrix (X × Q) (X × Q) ℂ,
      Subnormalised ωtilde ∧ partialTraceX ωtilde ≤ c • B ∧
      (ω - ωtilde).traceNorm ≤ 2 * Real.sqrt (c * δ) ∧
      BlockDiagonalOn (fun xq : X × Q => label xq.2) ωtilde := by
  obtain ⟨M, hM, hbound, hdist⟩ :=
    dominationTransfer X Q ω θ θtilde B c δ hc hδ hω hθ hθtilde hB hωθ hclose hθB
  have h := Finite.dephase_domination_witness label ω M B c (2 * Real.sqrt (c * δ))
    hω.1.isHermitian hM.1 hM.2 hbound hdist hωblocks hBblocks
  exact ⟨Finite.dephase (fun xq : X × Q => label xq.2) M,
    ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end CVQKD

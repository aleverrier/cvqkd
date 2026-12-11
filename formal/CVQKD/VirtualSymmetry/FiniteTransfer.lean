import CVQKD.VirtualSymmetry.GaussianReference
import CVQKD.TraceClass.DensityOrder
import CVQKD.Continuous.Domination

/-! Exact finite-matrix bridge to the existing continuous transfer theorem.
Both directions preserve the unhalved trace norm exactly. Finite-dimensional
Bochner integration is used only for the fixed canonical photon register. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
variable {I : Type*} [Fintype I] [DecidableEq I]

@[simp] theorem matrixHermitianCLM_mat (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixHermitianCLM T).mat = matrixOf T := rfl

@[simp] theorem matrixHermitianCLM_ofMatrix (M : HermitianMat I ℂ) :
    matrixHermitianCLM (ofMatrix M) = M := matrixHermitianEquiv.left_inv M

@[simp] theorem ofMatrix_matrixHermitianCLM (T : HermitianTC (EuclideanSpace ℂ I)) :
    ofMatrix (matrixHermitianCLM T) = T := matrixHermitianEquiv.right_inv T

@[simp] theorem matrixHermitianCLM_trace (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixHermitianCLM T).trace = realTrace T := matrixOf_trace T

@[simp] theorem matrixHermitianCLM_traceNorm (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixHermitianCLM T).mat.traceNorm = ‖T‖ := matrixOf_traceNorm T

theorem matrixHermitianCLM_nonneg_iff (T : HermitianTC (EuclideanSpace ℂ I)) :
    0 ≤ matrixHermitianCLM T ↔ Positive T := by
  constructor
  · intro h
    have hp := ofMatrix_positive h
    rwa [ofMatrix_matrixHermitianCLM] at hp
  · intro h
    exact HermitianMat.zero_le_iff.mpr (matrixOf_positive h)

theorem matrixHermitianCLM_le_iff (T S : HermitianTC (EuclideanSpace ℂ I)) :
    matrixHermitianCLM T ≤ matrixHermitianCLM S ↔ operator T ≤ operator S := by
  rw [← sub_nonneg, ← map_sub, matrixHermitianCLM_nonneg_iff, ← operator_le_iff_positive_sub]

theorem ofMatrix_operator_le_iff (M N : HermitianMat I ℂ) :
    operator (ofMatrix M) ≤ operator (ofMatrix N) ↔ M ≤ N := by
  rw [← matrixHermitianCLM_le_iff, matrixHermitianCLM_ofMatrix, matrixHermitianCLM_ofMatrix]

@[simp] theorem ofMatrix_norm (M : HermitianMat I ℂ) :
    ‖ofMatrix M‖ = M.mat.traceNorm := ofMatrix_traceNorm M

end CVQKD.TraceClass.HermitianTC

namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] [DecidableEq I] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

set_option maxHeartbeats 800000 in
/-- The previously checked continuous theorem in the exact new trace norm.
All hypotheses concern finite canonical densities; later physical assembly
proves each of them for actual heterodyne fields and compressed certificates. -/
theorem finiteTraceNorm_dominationTransfer
    (ω : X × Y → FiniteReference (I := I))
    (θ θtilde B : Y → FiniteReference (I := I))
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hω : Integrable ω (μ.prod ν)) (hω0 : ∀ᵐ z ∂μ.prod ν, Positive (ω z))
    (hmass : (∫ z, realTrace (ω z) ∂μ.prod ν) ≤ 1)
    (hθmeas : AEStronglyMeasurable θ ν) (htmeas : AEStronglyMeasurable θtilde ν)
    (hBmeas : AEStronglyMeasurable B ν)
    (hθ0 : ∀ᵐ y ∂ν, Positive (θ y)) (ht0 : ∀ᵐ y ∂ν, Positive (θtilde y))
    (hB0 : ∀ᵐ y ∂ν, Positive (B y))
    (hωθ : ∀ᵐ y ∂ν, operator (∫ x, ω (x,y) ∂μ) ≤ c • operator (θ y))
    (hcloseInt : Integrable (fun y => ‖θ y - θtilde y‖) ν)
    (hclose : (∫ y, ‖θ y - θtilde y‖ ∂ν) ≤ δ)
    (hθB : ∀ᵐ y ∂ν, operator (θtilde y) ≤ operator (B y)) :
    ∃ ωtilde : X × Y → FiniteReference (I := I),
      Integrable ωtilde (μ.prod ν) ∧ (∀ᵐ z ∂μ.prod ν, Positive (ωtilde z)) ∧
      (∫ z, realTrace (ωtilde z) ∂μ.prod ν) ≤ 1 ∧
      (∀ᵐ y ∂ν, operator (∫ x, ωtilde (x,y) ∂μ) ≤ c • operator (B y)) ∧
      Integrable (fun z => ‖ω z - ωtilde z‖) (μ.prod ν) ∧
      (∫ z, ‖ω z - ωtilde z‖ ∂μ.prod ν) ≤ 2 * Real.sqrt (c * δ) := by
  let M := matrixHermitianCLM (I := I)
  have hMpos (T : FiniteReference (I := I)) (hT : Positive T) : 0 ≤ M T :=
    (matrixHermitianCLM_nonneg_iff T).mpr hT
  have hMmarg : ∀ᵐ y ∂ν, (∫ x, M (ω (x,y)) ∂μ) ≤ c • M (θ y) := by
    filter_upwards [hω.prod_left_ae, hωθ] with y hy hdom
    rw [M.integral_comp_comm hy, ← map_smul]
    apply (matrixHermitianCLM_le_iff _ _).mpr
    simpa only [map_smul] using hdom
  have hMnorm (T S : FiniteReference (I := I)) :
      (M T - M S).mat.traceNorm = ‖T - S‖ := by
    rw [← map_sub]
    exact matrixHermitianCLM_traceNorm _
  have hMb : ∀ᵐ y ∂ν, M (θtilde y) ≤ M (B y) :=
    hθB.mono fun _ h => (matrixHermitianCLM_le_iff _ _).mpr h
  obtain ⟨W, hi, hp, hm, hd, hei, he⟩ := CVQKD.Continuous.dominationTransfer
    (fun z => M (ω z)) (fun y => M (θ y)) (fun y => M (θtilde y)) (fun y => M (B y))
    c δ hc hδ (M.integrable_comp hω) (hω0.mono fun _ h => hMpos _ h)
    (by simpa only [M, matrixHermitianCLM_trace] using hmass)
    (M.continuous.comp_aestronglyMeasurable hθmeas)
    (M.continuous.comp_aestronglyMeasurable htmeas)
    (M.continuous.comp_aestronglyMeasurable hBmeas)
    (hθ0.mono fun _ h => hMpos _ h) (ht0.mono fun _ h => hMpos _ h)
    (hB0.mono fun _ h => hMpos _ h) hMmarg
    (by simpa only [hMnorm] using hcloseInt) (by simpa only [hMnorm] using hclose) hMb
  refine ⟨fun z => ofMatrix (W z), ofMatrixCLM.integrable_comp hi,
    hp.mono (fun _ h => ofMatrix_positive h), ?_, ?_, ?_, ?_⟩
  · simpa only [ofMatrix_trace] using hm
  · filter_upwards [hi.prod_left_ae, hd] with y hy hdy
    have hmap := (ofMatrix_operator_le_iff _ _).mpr hdy
    rw [map_smul, ofMatrix_matrixHermitianCLM] at hmap
    change operator (∫ x, ofMatrixCLM (W (x,y)) ∂μ) ≤ _
    rw [ofMatrixCLM.integral_comp_comm hy]
    change operator (ofMatrix (∫ x, W (x,y) ∂μ)) ≤ _
    simpa only [map_smul] using hmap
  · have heq (z : X × Y) : ‖ω z - ofMatrix (W z)‖ = (M (ω z) - W z).mat.traceNorm := by
      simpa only [M, map_sub, matrixHermitianCLM_ofMatrix] using
        (matrixHermitianCLM_traceNorm (ω z - ofMatrix (W z))).symm
    simpa only [heq] using hei
  · have heq (z : X × Y) : ‖ω z - ofMatrix (W z)‖ = (M (ω z) - W z).mat.traceNorm := by
      simpa only [M, map_sub, matrixHermitianCLM_ofMatrix] using
        (matrixHermitianCLM_traceNorm (ω z - ofMatrix (W z))).symm
    simpa only [heq] using he

end CVQKD.VirtualSymmetry

import CVQKD.Amplitude.JointOnce
import CVQKD.HolevoScore.Kernel.Output
import CVQKD.HolevoScore.Kernel.Prehash
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

omit [SeparableSpace E] in
/-- Actual raw-equality blocks are exactly the existing good classical kernel;
the identity applies to the real field and to the same filtered witness. -/
theorem decodedBlocks_diagonal (w : Records n → HermitianTC E) (z : RawTargets n) :
    P.decodedBlocks w (z,z) = diagonalAssembly (fun Q =>
      P.goodKernel.mapDensity w (recordMeasure n) (z,Q)) := by
  unfold decodedBlocks
  congr 1
  funext Q
  apply densityIntegral_congr_ae
  apply Eventually.of_forall
  intro xy
  change P.decodedKernel.weight (z,(z,Q)) xy • w xy = P.goodKernel.weight (z,Q) xy • w xy
  congr 1
  have h := P.acceptedKernel_weight_partition (z,Q) xy
  rw [P.badKernel_eq_guess_mask] at h
  change (if P.guess z xy = some z then P.acceptedKernel.weight (z,Q) xy else 0) = _
  by_cases hg : P.guess z xy = some z
  · simpa only [hg, if_true, add_zero] using h
  · simp only [hg, if_false] at h ⊢
    linarith

end CVQKD.HolevoScore.KernelProtocol

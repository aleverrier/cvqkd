import CVQKD.V035.Protocol
import CVQKD.Batched.CompleteSemantics

/-! Exact normalization transfer for the literal batched program and its native
operator output. The quotients are real-number operations, without re-rounding
any threshold, finite announcement or reconstruction parameter. -/
noncomputable section
open scoped Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.V035
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  (P : HolevoScore.Protocol n m r q V) (hB : 0 < P.score.mB)
  {F K : Type*}

theorem normalized_execute_eq (hash : F → RawTargets n → K)
    (z : RawTargets n) (v : V) (f : F) (xy : Records n) :
    Batched.execute (Protocol.ofWeighted P hB).data.toKernel hash z v f xy =
      Batched.execute P.toKernel hash z v f xy := by
  rw [Protocol.ofWeighted_toKernel]

variable [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fintype F] [Fintype K] [DecidableEq K]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem normalized_native_actual_eq
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    Batched.nativeActualFlaggedState (Protocol.ofWeighted P hB).data.toKernel
      sourceParameter attack p hash =
    Batched.nativeActualFlaggedState P.toKernel sourceParameter attack p hash := by
  rw [Protocol.ofWeighted_toKernel]

theorem normalized_native_ideal_eq
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    Batched.nativeIdealFlaggedState (Protocol.ofWeighted P hB).data.toKernel
      sourceParameter attack p hash =
    Batched.nativeIdealFlaggedState P.toKernel sourceParameter attack p hash := by
  rw [Protocol.ofWeighted_toKernel]

end CVQKD.V035

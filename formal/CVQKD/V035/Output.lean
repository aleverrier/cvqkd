import CVQKD.V035.Protocol
import CVQKD.Batched.CompleteSemantics
import CVQKD.Batched.Properties

/-! Explicit complete-output contract for the normalized v0.35 protocol. -/
noncomputable section
open scoped Classical ComplexOrder
open MeasureTheory TopologicalSpace
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
  {F K : Type*} [Fintype F] [Fintype K] [DecidableEq K] [Nonempty K]

/-- Both full outputs are states of trace one; actual execution produces the
actual state; idealization retains Eve and the entire actual public transcript;
every actual abort block is copied identically. The accepted block is never
renormalized. The keys are explicit private coordinates of KeyOutputLabel. -/
theorem native_output_contract
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    let actual := Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash
    let ideal := Batched.nativeIdealFlaggedState P.data.toKernel sourceParameter attack p hash
    Positive actual ∧ Positive ideal ∧ realTrace actual = 1 ∧ realTrace ideal = 1 ∧
    Batched.completePublicMarginal P.data.toKernel actual =
      Batched.completePublicMarginal P.data.toKernel ideal ∧
    actual = diagonalAssembly
      ((CVQKD.Channels.nativeKernel sourceParameter
        (Batched.executionKernel P.data.toKernel p hp hash)).mapDensity
        (CVQKD.Channels.mixedModulationDensity n sourceParameter attack) (recordMeasure n)) ∧
    (∀ a : Batched.AbortTranscript P.data.toKernel,
      diagonalBlock (.inl a) actual = diagonalBlock (.inl a) ideal) := by
  obtain ⟨ha, hi, hta, hti⟩ :=
    Batched.native_complete_output_properties P.data.toKernel sourceParameter attack p hp hash
  refine ⟨ha, hi, hta, hti,
    (Batched.native_completePublicMarginal_ideal_eq_actual P.data.toKernel
      sourceParameter attack p hash).symm,
    Batched.nativeActualFlaggedState_eq_executionKernel P.data.toKernel
      sourceParameter attack p hp hash, ?_⟩
  intro a
  rw [Batched.nativeActualFlaggedState_eq, Batched.nativeIdealFlaggedState_eq]
  simp only [Batched.actualFlaggedKeyState, Batched.idealFlaggedKeyState,
    CVQKD.Security.withAbort, diagonalBlock_diagonalAssembly, Sum.elim_inl]

end CVQKD.V035

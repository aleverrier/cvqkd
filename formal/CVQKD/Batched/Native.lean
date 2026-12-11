import CVQKD.SecondSimplification.SourcePM
import CVQKD.Batched.Output

/-! Both keys and all abort transcripts in native preparation coordinates.
The direct source transport is applied block by block to the exact v0.25 batched score-test
kernels; it does not assume an output equivalence with a rectangle protocol. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Channels CVQKD.SecondSimplification CVQKD.Parallel.SourceReplacement
  CVQKD.Parallel.Reconciliation CVQKD.Security
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

/-- Both actual final keys, all actual messages and Eve, in native modulation
coordinates, with absent keys and exact two v0.25 transcript forms on abort. -/
def nativeActualFlaggedState (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    HermitianTC (CVQKD.TraceClass.Blocks (KeyOutputLabel P F K) E) :=
  withAbort
    ((nativeKernel sourceParameter (abortKernel P)).mapDensity
      (mixedModulationDensity n sourceParameter N) (recordMeasure n))
    (fun j => publicJointBlocks p hash (fun zz =>
      (nativeKernel sourceParameter (decodedKernel P)).mapDensity
        (mixedModulationDensity n sourceParameter N) (recordMeasure n)
          (zz.1, (zz.2, j.2))) j.1)

/-- The same actual abort output; on acceptance one correlated uniform pair
and the actual retained transcript/Eve marginal of the native output. -/
def nativeIdealFlaggedState (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    HermitianTC (CVQKD.TraceClass.Blocks (KeyOutputLabel P F K) E) :=
  withAbort
    ((nativeKernel sourceParameter (abortKernel P)).mapDensity
      (mixedModulationDensity n sourceParameter N) (recordMeasure n))
    (fun j => publicJointIdealBlocks p hash (fun zz =>
      (nativeKernel sourceParameter (decodedKernel P)).mapDensity
        (mixedModulationDensity n sourceParameter N) (recordMeasure n)
          (zz.1, (zz.2, j.2))) j.1)

omit [SeparableSpace E] in
theorem nativeActualFlaggedState_eq (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeActualFlaggedState P sourceParameter N p hash =
      actualFlaggedKeyState P p hash (mixedPMDensity n sourceParameter N) := by
  simp only [nativeActualFlaggedState, nativeKernel_output_direct,
    actualFlaggedKeyState]
  rfl

omit [SeparableSpace E] in
theorem nativeIdealFlaggedState_eq (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeIdealFlaggedState P sourceParameter N p hash =
      idealFlaggedKeyState P p hash (mixedPMDensity n sourceParameter N) := by
  simp only [nativeIdealFlaggedState, nativeKernel_output_direct,
    idealFlaggedKeyState]
  rfl

end CVQKD.Batched

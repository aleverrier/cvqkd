import CVQKD.Channels.PM
import CVQKD.Security.OutputProperties

/-! The literal protocol output in native Gaussian preparation coordinates.
Every classical operation reads X = conjugate(M)/lambda and the unchanged Y;
the density is the actual channel output under the native Gaussian modulation
law. Equality is proved for each retained-Eve block, including every abort. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.Parallel.Reconciliation
open CVQKD.Security

/-- The existing full-record kernel, evaluated at the protocol's rescaled
conjugated preparation record. The physical preparation itself remains M. -/
def nativeKernel {n : ℕ} {I : Type*} [Fintype I] (p : Parameter)
    (K : FiniteClassicalKernel (Records n) I) : FiniteClassicalKernel (Records n) I where
  weight i z := K.weight i ((recordPreparation n p).symm z)
  measurable i := (K.measurable i).comp (recordPreparation n p).symm.measurable
  nonneg i z := K.nonneg i ((recordPreparation n p).symm z)
  total_le_one z := K.total_le_one ((recordPreparation n p).symm z)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Full operator-valued transport of each classical output block. -/
theorem nativeKernel_output {n : ℕ} {I : Type*} [Fintype I] (p : Parameter)
    (N : BlockChannel n E) (K : FiniteClassicalKernel (Records n) I) :
    (nativeKernel p K).mapDensity (mixedModulationDensity n p N) (recordMeasure n) =
      K.mapDensity (mixedPMDensity n p N) (recordMeasure n) := by
  funext i
  have h := mixed_sourceReplacement_nativePM n p N (K.weight i)
  rw [mixed_sourceReplacement_density] at h
  exact h.symm

variable [SeparableSpace E]

/-- The native block integrals above have their integrability premises proved. -/
theorem nativeKernel_integrable {n : ℕ} {I : Type*} [Fintype I] (p : Parameter)
    (N : BlockChannel n E) (K : FiniteClassicalKernel (Records n) I) (i : I) :
    Integrable (fun z => K.weight i ((recordPreparation n p).symm z) •
      mixedModulationDensity n p N z) (recordMeasure n) :=
  weighted_mixedModulationDensity_integrable n p N (K.weight i)
    (K.measurable i) (K.nonneg i) (K.weight_le_one i)

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol n m r q V)
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

/-- Both actual final keys, all actual messages and Eve, in native modulation
coordinates, with absent keys and exact stage-specific transcripts on abort. -/
def nativeActualFlaggedState (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.KeyOutputLabel F K) E) :=
  withAbort
    ((nativeKernel sourceParameter P.abortKernel).mapDensity
      (mixedModulationDensity n sourceParameter N) (recordMeasure n))
    (fun j => publicJointBlocks p hash (fun zz =>
      (nativeKernel sourceParameter P.decodedKernel).mapDensity
        (mixedModulationDensity n sourceParameter N) (recordMeasure n)
          (zz.1, (zz.2, j.2))) j.1)

/-- The same actual abort output; on acceptance one correlated uniform pair
and the actual retained transcript/Eve marginal of the native output. -/
def nativeIdealFlaggedState (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.KeyOutputLabel F K) E) :=
  withAbort
    ((nativeKernel sourceParameter P.abortKernel).mapDensity
      (mixedModulationDensity n sourceParameter N) (recordMeasure n))
    (fun j => publicJointIdealBlocks p hash (fun zz =>
      (nativeKernel sourceParameter P.decodedKernel).mapDensity
        (mixedModulationDensity n sourceParameter N) (recordMeasure n)
          (zz.1, (zz.2, j.2))) j.1)

omit [SeparableSpace E] in
theorem nativeActualFlaggedState_eq (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeActualFlaggedState P sourceParameter N p hash =
      P.actualFlaggedKeyState p hash (mixedPMDensity n sourceParameter N) := by
  simp only [nativeActualFlaggedState, nativeKernel_output,
    ReconciliationProtocol.actualFlaggedKeyState]
  rfl

omit [SeparableSpace E] in
theorem nativeIdealFlaggedState_eq (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeIdealFlaggedState P sourceParameter N p hash =
      P.idealFlaggedKeyState p hash (mixedPMDensity n sourceParameter N) := by
  simp only [nativeIdealFlaggedState, nativeKernel_output,
    ReconciliationProtocol.idealFlaggedKeyState]
  rfl

theorem nativeActualFlaggedState_positive (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights p)
    (hash : F → RawTargets n → K) : Positive (nativeActualFlaggedState P sourceParameter N p hash) := by
  rw [nativeActualFlaggedState_eq]
  exact P.actualFlaggedKeyState_positive p hp hash (integrable_mixedPMDensity n sourceParameter N)
    (Eventually.of_forall (mixedPMDensity_positive n sourceParameter N))

theorem nativeActualFlaggedState_trace (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights p)
    (hash : F → RawTargets n → K) : realTrace (nativeActualFlaggedState P sourceParameter N p hash) = 1 := by
  rw [nativeActualFlaggedState_eq, P.actualFlaggedKeyState_trace p hp hash
    (integrable_mixedPMDensity n sourceParameter N)
    (Eventually.of_forall (mixedPMDensity_positive n sourceParameter N)), integral_mixedPMDensity_trace]

theorem nativeIdealFlaggedState_positive (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights p)
    (hash : F → RawTargets n → K) : Positive (nativeIdealFlaggedState P sourceParameter N p hash) := by
  rw [nativeIdealFlaggedState_eq]
  exact P.idealFlaggedKeyState_positive p hp hash (integrable_mixedPMDensity n sourceParameter N)
    (Eventually.of_forall (mixedPMDensity_positive n sourceParameter N))

theorem nativeIdealFlaggedState_trace [Nonempty K] (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights p)
    (hash : F → RawTargets n → K) : realTrace (nativeIdealFlaggedState P sourceParameter N p hash) = 1 := by
  rw [nativeIdealFlaggedState_eq, P.idealFlaggedKeyState_trace p hp hash
    (integrable_mixedPMDensity n sourceParameter N)
    (Eventually.of_forall (mixedPMDensity_positive n sourceParameter N)), integral_mixedPMDensity_trace]

end CVQKD.Channels

import CVQKD.Batched.Native
import CVQKD.Batched.Verification

/-! Positivity, input-trace preservation, native normalisation and correctness
for the complete v0.25 output. No accepted output is normalised. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.Channels CVQKD.SecondSimplification CVQKD.Parallel.SourceReplacement
  CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security CVQKD.Purification CVQKD.Fock
  CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem eb_complete_output_properties
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    Positive (actualFlaggedKeyState P p hash (rawDensity n (ofPositive ρ hρ))) ∧
    Positive (idealFlaggedKeyState P p hash (rawDensity n (ofPositive ρ hρ))) ∧
    realTrace (actualFlaggedKeyState P p hash (rawDensity n (ofPositive ρ hρ))) = (trace ρ).re ∧
    realTrace (idealFlaggedKeyState P p hash (rawDensity n (ofPositive ρ hρ))) = (trace ρ).re := by
  have hi := integrable_rawDensity n (ofPositive ρ hρ)
  have hpos : ∀ᵐ xy ∂recordMeasure n, Positive (rawDensity n (ofPositive ρ hρ) xy) :=
    Eventually.of_forall (rawDensity_positive n (show Positive (ofPositive ρ hρ) from hρ))
  refine ⟨actualFlaggedKeyState_positive P p hp hash hi hpos,
    idealFlaggedKeyState_positive P p hp hash hi hpos, ?_, ?_⟩
  · rw [actualFlaggedKeyState_trace P p hp hash hi hpos]
    exact integral_rawDensity_trace n (show Positive (ofPositive ρ hρ) from hρ)
  · rw [idealFlaggedKeyState_trace P p hp hash hi hpos]
    exact integral_rawDensity_trace n (show Positive (ofPositive ρ hρ) from hρ)

theorem eb_verification_bad_acceptance_strong
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1) :
    badAcceptedMass P (rawDensity n (ofPositive ρ hρ)) ≤
      (2 : ℝ)^(-(r : ℤ)) * wrongCandidateMass P (rawDensity n (ofPositive ρ hρ)) ∧
    (2 : ℝ)^(-(r : ℤ)) * wrongCandidateMass P (rawDensity n (ofPositive ρ hρ)) ≤
      (2 : ℝ)^(-(r : ℤ)) := by
  apply verification_bad_acceptance_strong P (integrable_rawDensity n _)
    (Eventually.of_forall (rawDensity_positive n (show Positive (ofPositive ρ hρ) from hρ)))
  rw [recordMeasure, integral_rawDensity_trace n (show Positive (ofPositive ρ hρ) from hρ)]
  exact htrace

omit [Nonempty K] in
/-- Actual final-key correctness for every positive EB input of trace at most one. -/
theorem eb_correctness
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    outputMismatchMass P (actualFlaggedKeyState P p hash (rawDensity n (ofPositive ρ hρ))) ≤
      (2 : ℝ)^(-(r : ℤ)) := by
  rw [outputMismatchMass_actual]
  apply actualOutputMismatchMass_le P p hp hash (integrable_rawDensity n _)
    (Eventually.of_forall (rawDensity_positive n (show Positive (ofPositive ρ hρ) from hρ)))
  rw [recordMeasure, integral_rawDensity_trace n (show Positive (ofPositive ρ hρ) from hρ)]
  exact htrace

theorem native_complete_output_properties (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    Positive (nativeActualFlaggedState P sourceParameter N p hash) ∧
    Positive (nativeIdealFlaggedState P sourceParameter N p hash) ∧
    realTrace (nativeActualFlaggedState P sourceParameter N p hash) = 1 ∧
    realTrace (nativeIdealFlaggedState P sourceParameter N p hash) = 1 := by
  rw [nativeActualFlaggedState_eq, nativeIdealFlaggedState_eq]
  have hi := mixedPMDensity_integrable_traceLimit n sourceParameter N
  have hpos : ∀ᵐ xy ∂recordMeasure n, Positive (mixedPMDensity n sourceParameter N xy) :=
    Eventually.of_forall (mixedPMDensity_positive n sourceParameter N)
  refine ⟨actualFlaggedKeyState_positive P p hp hash hi hpos,
    idealFlaggedKeyState_positive P p hp hash hi hpos, ?_, ?_⟩
  · rw [actualFlaggedKeyState_trace P p hp hash hi hpos]
    exact mixedPMDensity_trace_traceLimit n sourceParameter N
  · rw [idealFlaggedKeyState_trace P p hp hash hi hpos]
    exact mixedPMDensity_trace_traceLimit n sourceParameter N

omit [Nonempty K] in
theorem native_correctness (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    outputMismatchMass P (nativeActualFlaggedState P sourceParameter N p hash) ≤
      (2 : ℝ)^(-(r : ℤ)) := by
  rw [nativeActualFlaggedState_eq, outputMismatchMass_actual]
  apply actualOutputMismatchMass_le P p hp hash
    (mixedPMDensity_integrable_traceLimit n sourceParameter N)
    (Eventually.of_forall (mixedPMDensity_positive n sourceParameter N))
  exact (mixedPMDensity_trace_traceLimit n sourceParameter N).le

theorem native_verification_bad_acceptance_strong (sourceParameter : Parameter)
    (N : BlockChannel n E) :
    badAcceptedMass P (mixedPMDensity n sourceParameter N) ≤
      (2 : ℝ)^(-(r : ℤ)) * wrongCandidateMass P (mixedPMDensity n sourceParameter N) ∧
    (2 : ℝ)^(-(r : ℤ)) * wrongCandidateMass P (mixedPMDensity n sourceParameter N) ≤
      (2 : ℝ)^(-(r : ℤ)) :=
  verification_bad_acceptance_strong P (mixedPMDensity_integrable_traceLimit n sourceParameter N)
    (Eventually.of_forall (mixedPMDensity_positive n sourceParameter N))
    (mixedPMDensity_trace_traceLimit n sourceParameter N).le

end CVQKD.Batched

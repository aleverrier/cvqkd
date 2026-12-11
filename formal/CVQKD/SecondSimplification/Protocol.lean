import CVQKD.SecondSimplification.Certificate
import CVQKD.SecondSimplification.SourcePM
import CVQKD.Amplitude.ProtocolSharp

/-! Complete second-simplification endpoints for the unchanged actual outputs.
The supplied-resource bridge is reused; the Gaussian resource is constructed
here from the new actual certificate, not from an old security endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Integration.ReconciliationProtocol
open CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Operator CVQKD.Parallel.Probability
  CVQKD.Parallel.Reconciliation CVQKD.Energy
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.Parallel.Reconciliation.ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Actual all-attack continuous resource through coherent amplitudes.
The certificate, reconstruction, spectra and recovery are constructed; the
confidence Holevo upper bound is the unchanged parameter-selection premise. -/
theorem actual_second_continuous_resource
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1) :
    ContinuousResourceConclusion n cutoff η (exponent n chiBar t)
      (amplitudeResourceError n cutoff η P.energyRadius (componentError t u)) (virtualGramEvent n P.rectangle.region) bobVariance (ofPositive ρ hρ) := by
  let cert := actualCertificates n P.four_le_n η hη0 hη1 t u chiBar ht hu hun
    P.rectangle.lower P.rectangle.upper hchi
  have hAi : AcceptanceInvariant n (gramAcceptance n P.rectangle.lower P.rectangle.upper) := by
    rw [gramAcceptance_agreement n P.rectangle]
    exact P.virtual_event_invariant
  have hB : ∀ z ∈ gramAcceptance n P.rectangle.lower P.rectangle.upper,
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ P.energyRadius := by
    rw [gramAcceptance_agreement n P.rectangle]
    exact P.virtual_event_energy_bound
  have result := arbitraryAmplitudeReduction_sharp n P.four_le_n cutoff η hη0 hη1 herr
    (gramAcceptance n P.rectangle.lower P.rectangle.upper)
    (measurableSet_gramAcceptance n P.rectangle.lower P.rectangle.upper)
    hAi P.energyRadius P.energyRadius_pos hB
    (componentError t u) (exponent n chiBar t) cert ρ hρ htrace
  change ContinuousResourceConclusion n cutoff η (exponent n chiBar t)
    (amplitudeResourceError n cutoff η P.energyRadius (componentError t u)) (gramAcceptance n P.rectangle.lower P.rectangle.upper) bobVariance (ofPositive ρ hρ) at result
  simpa only [gramAcceptance_agreement n P.rectangle] using result

end CVQKD.Integration.ReconciliationProtocol

namespace CVQKD.Integration.ReconciliationProtocol
open CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components
  CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Security
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.Parallel.Reconciliation.ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Complete strengthened theorem for both actual keys and unchanged abort. -/
theorem actual_second_protocol_joint_key_abort
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.actualFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ)) -
      P.idealFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ))‖ ≤
      amplitudeResourceError n cutoff η P.energyRadius (componentError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  exact continuous_resource_joint_key_abort P cutoff η hη0 hη1 herr
    (exponent n chiBar t)
    (amplitudeResourceError n cutoff η P.energyRadius (componentError t u)) ρ hρ htrace
    (actual_second_continuous_resource P cutoff η hη0 hη1 herr
      t u chiBar ht hu hun hchi ρ hρ htrace) p hp hash hh ell hcard εPA hε hlen

/-- The same result for arbitrary mixed CPTP block attacks. -/
theorem pm_cptp_second_protocol_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.actualFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack) -
      P.idealFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack)‖ ≤
      amplitudeResourceError n cutoff η P.energyRadius (componentError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let state := mixedTraceState n sourceParameter attack
  have hpos : Positive state := mixedTraceState_positive n sourceParameter attack
  have htr : (trace (toTC state)).re ≤ 1 := by
    change realTrace state ≤ 1
    rw [mixedTraceState_trace]
  have he : ofPositive (toTC state) hpos = state := by
    apply operator_injective
    rfl
  have hsec := actual_second_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, mixedTraceState_density] using hsec


/-- Literal native prepare-and-measure output through the amplitude route. -/
theorem pm_cptp_native_second_protocol_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P sourceParameter attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P sourceParameter attack p hash‖ ≤
      amplitudeResourceError n cutoff η P.energyRadius (componentError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  rw [nativeActualFlaggedState_eq_direct, nativeIdealFlaggedState_eq_direct]
  exact pm_cptp_second_protocol_joint_key_abort P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hlen

end CVQKD.Integration.ReconciliationProtocol

import CVQKD.ThreeStatistic.Protocol
import CVQKD.ThreeStatistic.Certificate
import CVQKD.SecondSimplification.ProjectedProtocol

/-! Complete three-statistic security via the unchanged continuous-record,
CPTP-source, finite-message, verification and extraction constructions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.ThreeStatistic
open CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Components CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
  CVQKD.Parallel.Probability CVQKD.Security CVQKD.Integration CVQKD.Energy
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol3 n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The actual certificate is constructed over the full complex comparison family. -/
theorem actual_three_statistic_continuous_resource
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet3 n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n cutoff η (exponent n chiBar t)
      (amplitudeResourceError n cutoff η P.asLegacy.energyRadius (componentError3 t u))
      (virtualGramEvent n P.asLegacy.rectangle.region) bobVariance (ofPositive ρ hρ) := by
  let cert := actualCertificates3 n P.asLegacy.four_le_n η hη0 hη1 t u chiBar ht hu hun
    P.rectangle.lower P.rectangle.upper hchi
  have hB : ∀ z ∈ gramAcceptance3 n P.rectangle.lower P.rectangle.upper,
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ P.asLegacy.energyRadius :=
    gramAcceptance3_energy_bound n P.n_pos P.rectangle
  have result := arbitraryProjectedReduction_sharp n P.asLegacy.four_le_n cutoff η hη0 hη1 herr
    (gramAcceptance3 n P.rectangle.lower P.rectangle.upper)
    (measurableSet_gramAcceptance3 n P.rectangle.lower P.rectangle.upper)
    (gramAcceptance3_invariant n P.rectangle) P.asLegacy.energyRadius P.asLegacy.energyRadius_pos hB
    (componentError3 t u) (exponent n chiBar t) cert ρ hρ htrace
  rw [P.legacy_virtual_eq]
  exact result

/-- Complete strengthened theorem for both actual keys and unchanged abort. -/
theorem actual_three_statistic_protocol_joint_key_abort
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet3 n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.asLegacy.actualFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ)) -
      P.asLegacy.idealFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ))‖ ≤
      amplitudeResourceError n cutoff η P.asLegacy.energyRadius (componentError3 t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  exact CVQKD.Integration.ReconciliationProtocol.subnormal_resource_joint_key_abort P.asLegacy cutoff η hη0 hη1 herr
    (exponent n chiBar t)
    (amplitudeResourceError n cutoff η P.asLegacy.energyRadius (componentError3 t u)) ρ hρ htrace
    (actual_three_statistic_continuous_resource P cutoff η hη0 hη1 herr
      t u chiBar ht hu hun hchi ρ hρ htrace) p hp hash hh ell hcard εPA hε hlen

/-- The same result for arbitrary mixed CPTP block attacks. -/
theorem pm_cptp_three_statistic_protocol_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet3 n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.asLegacy.actualFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack) -
      P.asLegacy.idealFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack)‖ ≤
      amplitudeResourceError n cutoff η P.asLegacy.energyRadius (componentError3 t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let state := mixedTraceState n sourceParameter attack
  have hpos : Positive state := mixedTraceState_positive n sourceParameter attack
  have htr : (trace (toTC state)).re ≤ 1 := by
    change realTrace state ≤ 1
    rw [mixedTraceState_trace]
  have he : ofPositive (toTC state) hpos = state := by
    apply operator_injective
    rfl
  have hsec := actual_three_statistic_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, mixedTraceState_density] using hsec


/-- Literal native prepare-and-measure output through the amplitude route. -/
theorem pm_cptp_native_three_statistic_protocol_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet3 n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P.asLegacy sourceParameter attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P.asLegacy sourceParameter attack p hash‖ ≤
      amplitudeResourceError n cutoff η P.asLegacy.energyRadius (componentError3 t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  rw [nativeActualFlaggedState_eq_direct, nativeIdealFlaggedState_eq_direct]
  exact pm_cptp_three_statistic_protocol_joint_key_abort P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hlen

end CVQKD.ThreeStatistic

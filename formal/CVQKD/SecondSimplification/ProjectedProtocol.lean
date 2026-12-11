import CVQKD.SecondSimplification.ProjectedReduction
import CVQKD.SecondSimplification.SubnormalHashing
import CVQKD.SecondSimplification.SubnormalPrehash
import CVQKD.SecondSimplification.Certificate
import CVQKD.SecondSimplification.SourcePM
import CVQKD.Amplitude.ProtocolSharp

/-! Complete native second-simplification theorem with projection-based TNI
auxiliary recovery and subnormalised references. The physical CPTP attack,
actual outputs and all assumptions remain those of the preserved endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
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

omit [Nontrivial E] in
/-- Narrow downstream bridge from a complete continuous-resource conclusion.
Only the good kernel is extracted; positive raw-bad mass is then charged once. -/
theorem subnormal_resource_joint_key_abort
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (b d : ℝ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1)
    (hresource : SubnormalResourceConclusion n cutoff η b d
      (virtualGramEvent n P.rectangle.region) bobVariance (ofPositive ρ hρ))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.actualFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ)) -
      P.idealFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ))‖ ≤
      d + (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let := normalizedMeasure_probability n P.four_le_n hη0 hη1
  have hA := measurableSet_virtualGramEvent n P.rectangle
  obtain ⟨W, σ, hi, hwp, hwm, _hei, he, hσm, hσn, hd⟩ :=
    hresource
  have hσp := hσn.mono (fun _ h => h.1)
  have hσt := hσn.mono (fun _ h => h.2)
  have hwidth : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hreal := integrable_acceptedDensity n hA (ofPositive ρ hρ)
  have hrealp : ∀ᵐ z ∂recordMeasure n,
      Positive (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ) z) :=
    Eventually.of_forall (acceptedDensity_positive n _ hρ)
  obtain ⟨hsp, hst, hWp, hWm, hWd, hdist⟩ := P.fullWitness_prehash_subnormal
    actual_covariance_measurable.2.1 hwidth hσm hσp hσt
    (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ)) W
    hreal hi hrealp hwp hwm
    (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b)
    (d) he hd
  have hsame : P.goodKernel.mapDensity
      (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ)) (recordMeasure n) =
      P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) :=
    P.goodKernel_virtual_indicator_eq _
  rw [hsame] at hdist
  have hir : Integrable (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) := integrable_rawDensity n _
  have hpr : ∀ᵐ z ∂recordMeasure n, Positive (rawDensity n (ofPositive ρ hρ) z) :=
    Eventually.of_forall (rawDensity_positive n hρ)
  have hmr : (∫ z, realTrace (rawDensity n (ofPositive ρ hρ) z) ∂recordMeasure n) ≤ 1 := by
    change (∫ z, realTrace (rawDensity n (ofPositive ρ hρ) z) ∂volume.prod volume) ≤ 1
    rw [integral_rawDensity_trace n (ρ := ofPositive ρ hρ) hρ]
    exact htrace
  have hcp := deFinettiCoefficient_pos n P.four_le_n cutoff hη0 hη1 herr
  have hsec := subnormal_retained_extraction p hp hash hh ell hcard
    (P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n))
    (P.goodKernel.mapDensity W (recordMeasure n))
    (P.prehashReference bobVariance σ (normalizedMeasure n η))
    (P.prehashCoefficient (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b)) d
    hWp hsp hst (by unfold CVQKD.Parallel.Reconciliation.ReconciliationProtocol.prehashCoefficient; positivity)
    hWd hWm hdist
  have hpab := manuscript_key_length_pa_bound ell n m r (deFinettiCoefficient n cutoff η)
    (b) εPA hcp hε hlen
  unfold CVQKD.Parallel.Reconciliation.ReconciliationProtocol.prehashCoefficient at hsec
  have hgood : secrecyDefect p hash (fun z => diagonalAssembly (fun Q =>
      P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) (z,Q))) ≤
      d + εPA / 2 := by linarith
  have hj := publicJoint_distance_good_bad p hp hash
    (P.decodedBlocks (rawDensity n (ofPositive ρ hρ))) (P.decodedBlocks_positive hir hpr)
  simp_rw [P.decodedBlocks_diagonal] at hj
  rw [P.decodedBlocks_mismatchMass hir hpr] at hj
  have hb := P.actual_incorrectAccepted_mass_le hir hpr hmr
  rw [P.actualFlagged_distance_eq_accepted, P.actualAccepted_distance_eq_joint]
  linarith

end CVQKD.Integration.ReconciliationProtocol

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
theorem actual_projected_second_continuous_resource
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n cutoff η (exponent n chiBar t)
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
  have result := arbitraryProjectedReduction_sharp n P.four_le_n cutoff η hη0 hη1 herr
    (gramAcceptance n P.rectangle.lower P.rectangle.upper)
    (measurableSet_gramAcceptance n P.rectangle.lower P.rectangle.upper)
    hAi P.energyRadius P.energyRadius_pos hB
    (componentError t u) (exponent n chiBar t) cert ρ hρ htrace
  change SubnormalResourceConclusion n cutoff η (exponent n chiBar t)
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
theorem actual_projected_second_protocol_joint_key_abort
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
  exact subnormal_resource_joint_key_abort P cutoff η hη0 hη1 herr
    (exponent n chiBar t)
    (amplitudeResourceError n cutoff η P.energyRadius (componentError t u)) ρ hρ htrace
    (actual_projected_second_continuous_resource P cutoff η hη0 hη1 herr
      t u chiBar ht hu hun hchi ρ hρ htrace) p hp hash hh ell hcard εPA hε hlen

/-- The same result for arbitrary mixed CPTP block attacks. -/
theorem pm_cptp_projected_second_protocol_joint_key_abort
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
  have hsec := actual_projected_second_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, mixedTraceState_density] using hsec


/-- Literal native prepare-and-measure output through the amplitude route. -/
theorem pm_cptp_native_projected_second_protocol_joint_key_abort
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
  exact pm_cptp_projected_second_protocol_joint_key_abort P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hlen

end CVQKD.Integration.ReconciliationProtocol

import CVQKD.Amplitude.Reduction
import CVQKD.Security.ProtocolOutput
import CVQKD.Channels.Protocol

/-! The actual amplitude-based protocol endpoint, first preserving the old
energy and verification accounting. The coherent certificate is constructed
through the new reduction; no old final security theorem is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Integration.ReconciliationProtocol
open CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components
  CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Security
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.Parallel.Reconciliation.ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Actual Bob secrecy using the explicitly constructed Gaussian amplitudes. -/
theorem actual_amplitude_protocol_secrecy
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
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - certificateExponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    secrecyDefect p hash (fun z => diagonalAssembly (fun Q =>
      P.acceptedKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) (z,Q))) ≤
      P.continuousResourceError cutoff η (amplitudeError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let := normalizedMeasure_probability n P.four_le_n hη0 hη1
  have hA := measurableSet_virtualGramEvent n P.rectangle
  obtain ⟨W, σ, hi, hwp, hwm, _hei, he, hσm, hσn, _hfi, _hri, _hrp, _hrm, hd⟩ :=
    actual_amplitude_continuous_resource P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi ρ hρ htrace
  have hσp := hσn.mono (fun _ h => h.1)
  have hσt := hσn.mono (fun _ h => h.2)
  have hwidth : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hreal := integrable_acceptedDensity n hA (ofPositive ρ hρ)
  have hrealp : ∀ᵐ z ∂recordMeasure n,
      Positive (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ) z) :=
    Eventually.of_forall (acceptedDensity_positive n _ hρ)
  obtain ⟨hsp, hst, hWp, hWm, hWd, hdist⟩ := P.fullWitness_prehash
    actual_covariance_measurable.2.1 hwidth hσm hσp hσt
    (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ)) W
    hreal hi hrealp hwp hwm
    (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ certificateExponent n chiBar t)
    (P.continuousResourceError cutoff η (amplitudeError t u)) he hd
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
  have hbad := P.accepted_good_distance_le hir hpr hmr
  have hcp := deFinettiCoefficient_pos n P.four_le_n cutoff hη0 hη1 herr
  have hsec := retained_transcript_extraction p hp hash hh ell hcard
    (P.acceptedKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n))
    (P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n))
    (P.goodKernel.mapDensity W (recordMeasure n))
    (P.prehashReference bobVariance σ (normalizedMeasure n η))
    (P.prehashCoefficient (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ certificateExponent n chiBar t))
    (P.continuousResourceError cutoff η (amplitudeError t u)) ((2 : ℝ) ^ (-(r : ℤ)))
    hWp hsp hst (by unfold CVQKD.Parallel.Reconciliation.ReconciliationProtocol.prehashCoefficient; positivity)
    hWd hWm hdist hbad.1 hbad.2
  have hpab := manuscript_key_length_pa_bound ell n m r (deFinettiCoefficient n cutoff η)
    (certificateExponent n chiBar t) εPA hcp hε hlen
  unfold CVQKD.Parallel.Reconciliation.ReconciliationProtocol.prehashCoefficient at hsec
  linarith

/-- Both actual keys and unchanged abort through the amplitude route. -/
theorem actual_amplitude_protocol_joint_key_abort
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
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - certificateExponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.actualFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ)) -
      P.idealFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ))‖ ≤
      P.continuousResourceError cutoff η (amplitudeError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  have hi := integrable_rawDensity n (ofPositive ρ hρ)
  have hwp : ∀ᵐ xy ∂recordMeasure n, Positive (rawDensity n (ofPositive ρ hρ) xy) :=
    Eventually.of_forall (rawDensity_positive n (ρ := ofPositive ρ hρ) hρ)
  have hm : (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂recordMeasure n) ≤ 1 := by
    change (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂volume.prod volume) ≤ 1
    rw [integral_rawDensity_trace n (ρ := ofPositive ρ hρ) hρ]
    exact htrace
  have hs := actual_amplitude_protocol_secrecy P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    ρ hρ htrace p hp hash hh ell hcard εPA hε hlen
  have hc := P.actual_final_mismatch_mass_le p hp hash hi hwp hm
  have hj := publicJoint_distance_le p hp hash (P.decodedBlocks (rawDensity n (ofPositive ρ hρ)))
    (P.decodedBlocks_positive hi hwp)
  rw [P.decodedBlocks_bobMarginal hi hwp] at hj
  rw [P.actualFlagged_distance_eq_accepted, P.actualAccepted_distance_eq_joint]
  linarith


/-- The same result for arbitrary mixed CPTP block attacks. -/
theorem pm_cptp_amplitude_protocol_joint_key_abort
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
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - certificateExponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.actualFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack) -
      P.idealFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack)‖ ≤
      P.continuousResourceError cutoff η (amplitudeError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let state := CVQKD.Channels.mixedAttackedState n sourceParameter attack
  have hpos : Positive state := CVQKD.Channels.mixedAttackedState_positive n sourceParameter attack
  have htr : (trace (toTC state)).re ≤ 1 := by
    change realTrace state ≤ 1
    rw [CVQKD.Channels.mixedAttackedState_trace]
  have he : ofPositive (toTC state) hpos = state := by
    apply operator_injective
    rfl
  have hsec := actual_amplitude_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, CVQKD.Channels.mixed_sourceReplacement_density] using hsec


/-- Literal native prepare-and-measure output through the amplitude route. -/
theorem pm_cptp_native_amplitude_protocol_joint_key_abort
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
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - certificateExponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P sourceParameter attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P sourceParameter attack p hash‖ ≤
      P.continuousResourceError cutoff η (amplitudeError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  rw [CVQKD.Channels.nativeActualFlaggedState_eq, CVQKD.Channels.nativeIdealFlaggedState_eq]
  exact pm_cptp_amplitude_protocol_joint_key_abort P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hlen

end CVQKD.Integration.ReconciliationProtocol

import CVQKD.Integration.ComponentCertificate
import CVQKD.Integration.ExtractionBridge
import CVQKD.Parallel.SourceReplacement.Output

/-! The fixed measurable protocol, with constructed Gaussian comparison
certificates. These results retain the original parameter conditions and a
specified confidence-region Holevo upper bound. They do not assert the
unrestricted nonmeasurable decoder wording or a general-channel PM bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Integration
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability

/-- Equality of the two workers' literal X-dagger-Y statistics. -/
theorem empiricalGram_agreement (n : ℕ) (z : Records n) :
    CVQKD.Parallel.Probability.empiricalGram n z =
      CVQKD.Parallel.Reconciliation.empiricalGram n z.1 z.2 := by
  unfold CVQKD.Parallel.Probability.empiricalGram CVQKD.Parallel.Reconciliation.empiricalGram
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Both packages use the same inclusive rectangular virtual event. -/
theorem gramAcceptance_agreement (n : ℕ) (E : GramRectangle) :
    gramAcceptance n E.lower E.upper = virtualGramEvent n E.region := by
  ext z
  change CVQKD.Parallel.Probability.empiricalGram n z ∈ Set.Icc E.lower E.upper ↔
    CVQKD.Parallel.Reconciliation.empiricalGram n z.1 z.2 ∈ E.region
  rw [empiricalGram_agreement]
  rfl

namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.Parallel.Reconciliation.ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Actual Bob-key secrecy. The component certificate and all its analytic
fields are constructed, not hypotheses of this theorem. -/
theorem actual_protocol_secrecy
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
      P.continuousResourceError cutoff η (certificateError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  have cert := actualComponentCertificates n P.four_le_n η hη0 hη1 t u chiBar ht hu hun
    P.rectangle.lower P.rectangle.upper hchi
  rw [gramAcceptance_agreement n P.rectangle] at cert
  exact arbitraryInput_extraction_key_length P cutoff η hη0 hη1 herr
    (certificateError t u) (certificateExponent n chiBar t)
    (by unfold certificateError; positivity) cert ρ hρ htrace p hp hash hh ell hcard εPA hε hlen

/-- The literal state formulation uses the actual full transcript/Eve
marginal in the ideal comparison, including the independent public hash seed. -/
theorem actual_protocol_public_state_secrecy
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
    let ω := fun z => diagonalAssembly (fun Q =>
      P.acceptedKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) (z,Q))
    (1 / 2 : ℝ) * ‖publicSeedState p hash ω - publicSeedIdeal (K := K) p ω‖ ≤
      P.continuousResourceError cutoff η (certificateError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  dsimp only
  rw [← secrecyDefect_eq_publicSeed p hp hash]
  exact actual_protocol_secrecy P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    ρ hρ htrace p hp hash hh ell hcard εPA hε hlen

omit [Fintype K] [DecidableEq K] [Nonempty K] in
/-- Raw mismatch is a stronger correctness error than mismatch after a
common hash. This implication needs no stochastic hash premise. -/
theorem final_hash_mismatch_implies_raw (hash : RawTargets n → K)
    (z zhat : RawTargets n) (h : hash z ≠ hash zhat) : z ≠ zhat := by
  intro he
  exact h (congrArg hash he)

/-- Correctness and secrecy together, with no certificate premise and no
normalization by passing probability. The raw mismatch bound also bounds
accepted unequal final keys by the preceding deterministic implication. -/
theorem actual_protocol_correctness_and_secrecy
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
    let raw := rawDensity n (ofPositive ρ hρ)
    let ω := fun z => diagonalAssembly (fun Q => P.acceptedKernel.mapDensity raw (recordMeasure n) (z,Q))
    (∑ i, realTrace (P.badKernel.mapDensity raw (recordMeasure n) i)) ≤ (2 : ℝ) ^ (-(r : ℤ)) ∧
    secrecyDefect p hash ω ≤ P.continuousResourceError cutoff η (certificateError t u) +
      (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 ∧
    (∑ i, realTrace (P.badKernel.mapDensity raw (recordMeasure n) i)) + secrecyDefect p hash ω ≤
      P.continuousResourceError cutoff η (certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  have hs := actual_protocol_secrecy P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    ρ hρ htrace p hp hash hh ell hcard εPA hε hlen
  have hm : (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂recordMeasure n) ≤ 1 := by
    change (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂volume.prod volume) ≤ 1
    rw [integral_rawDensity_trace n (ρ := ofPositive ρ hρ) hρ]
    exact htrace
  have hc := P.actual_incorrectAccepted_mass_le (integrable_rawDensity n _)
    (Eventually.of_forall (rawDensity_positive n (ρ := ofPositive ρ hρ) hρ)) hm
  exact ⟨hc,hs,by linarith⟩

/-- Prepare-and-measure in the exact displayed X,Y coordinates, for every
whole-block isometric attack admitted by W6. No channel-dilation hypothesis is
introduced or silently asserted. The native modulation Jacobian and Gaussian
law remain the exact proved W6 identities. -/
theorem pm_isometric_protocol_secrecy
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Parallel.SourceReplacement.BlockAttack n E)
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
    secrecyDefect p hash (fun z => diagonalAssembly (fun Q =>
      P.acceptedKernel.mapDensity (CVQKD.Parallel.SourceReplacement.pmDensity n sourceParameter attack)
        (recordMeasure n) (z,Q))) ≤
      P.continuousResourceError cutoff η (certificateError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let state := CVQKD.Parallel.SourceReplacement.attackedState n sourceParameter attack
  have hpos : Positive state := CVQKD.Parallel.SourceReplacement.attackedState_positive n sourceParameter attack
  have htr : (trace (toTC state)).re ≤ 1 := by
    change realTrace state ≤ 1
    rw [CVQKD.Parallel.SourceReplacement.attackedState_trace]
  have he : ofPositive (toTC state) hpos = state := by
    apply operator_injective
    rfl
  have hsec := actual_protocol_secrecy P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, CVQKD.Parallel.SourceReplacement.sourceReplacement_density] using hsec

end ReconciliationProtocol
end CVQKD.Integration

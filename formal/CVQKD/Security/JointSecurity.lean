import CVQKD.Integration.ProtocolSecurity
import CVQKD.Security.ProtocolOutput

/-! Actual joint Alice/Bob keys and abort under ideal authenticated delivery
of the fixed protocol messages. All analytic component certificates are already
constructed. The ideal has the actual retained marginal and unchanged abort
blocks; acceptance is never normalised. These are literal output-state bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Integration
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability

open CVQKD.Security

namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.Parallel.Reconciliation.ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Literal two-party security, including actual abort behaviour, for the
stipulated ideal authenticated protocol. Alice uses her actual decoder output.
The unchanged d is qtail + 2 sqrt(qtail) + 2 sqrt(c_dF delta); delta and b0 are
exactly the established certificate expressions. No new factor is introduced. -/
theorem actual_protocol_joint_key_abort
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
      P.continuousResourceError cutoff η (certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  have hi := integrable_rawDensity n (ofPositive ρ hρ)
  have hwp : ∀ᵐ xy ∂recordMeasure n, Positive (rawDensity n (ofPositive ρ hρ) xy) :=
    Eventually.of_forall (rawDensity_positive n (ρ := ofPositive ρ hρ) hρ)
  have hm : (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂recordMeasure n) ≤ 1 := by
    change (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂volume.prod volume) ≤ 1
    rw [integral_rawDensity_trace n (ρ := ofPositive ρ hρ) hρ]
    exact htrace
  have hs := actual_protocol_secrecy P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    ρ hρ htrace p hp hash hh ell hcard εPA hε hlen
  have hc := P.actual_final_mismatch_mass_le p hp hash hi hwp hm
  have hj := publicJoint_distance_le p hp hash (P.decodedBlocks (rawDensity n (ofPositive ρ hρ)))
    (P.decodedBlocks_positive hi hwp)
  rw [P.decodedBlocks_bobMarginal hi hwp] at hj
  rw [P.actualFlagged_distance_eq_accepted, P.actualAccepted_distance_eq_joint]
  linarith

/-- The corresponding accepted substate bound; no division by pass probability. -/
theorem actual_protocol_joint_key_accepted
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
    (1 / 2 : ℝ) * ‖P.actualAcceptedKeyState p hash (rawDensity n (ofPositive ρ hρ)) -
      P.idealAcceptedKeyState p hash (rawDensity n (ofPositive ρ hρ))‖ ≤
      P.continuousResourceError cutoff η (certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  have h := actual_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    ρ hρ htrace p hp hash hh ell hcard εPA hε hlen
  rwa [P.actualFlagged_distance_eq_accepted] at h

/-- Exact prepare-and-measure joint-key/abort output for whole-block isometries.
The separate normal-CPTP bridge is not presumed by this checkpoint. -/
theorem pm_isometric_protocol_joint_key_abort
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
    (1 / 2 : ℝ) * ‖P.actualFlaggedKeyState p hash
        (CVQKD.Parallel.SourceReplacement.pmDensity n sourceParameter attack) -
      P.idealFlaggedKeyState p hash
        (CVQKD.Parallel.SourceReplacement.pmDensity n sourceParameter attack)‖ ≤
      P.continuousResourceError cutoff η (certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let state := CVQKD.Parallel.SourceReplacement.attackedState n sourceParameter attack
  have hpos : Positive state := CVQKD.Parallel.SourceReplacement.attackedState_positive n sourceParameter attack
  have htr : (trace (toTC state)).re ≤ 1 := by
    change realTrace state ≤ 1
    rw [CVQKD.Parallel.SourceReplacement.attackedState_trace]
  have he : ofPositive (toTC state) hpos = state := by
    apply operator_injective
    rfl
  have hsec := actual_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, CVQKD.Parallel.SourceReplacement.sourceReplacement_density] using hsec

end ReconciliationProtocol
end CVQKD.Integration

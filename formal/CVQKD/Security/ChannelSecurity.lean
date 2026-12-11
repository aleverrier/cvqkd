import CVQKD.Security.JointSecurity
import CVQKD.Channels.Protocol

/-! Actual mixed-channel PM joint-key/abort security under ideal authenticated
delivery of the prescribed protocol messages. All source and density transports
are exact and introduce no security error. The actual retained marginal and
abort Eve state are preserved; acceptance is never normalised. -/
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

/-- Actual PM joint keys and abort for every whole-block Schrödinger CPTP
channel in the explicit trace-class convention. The direct mixed-state source
and full record-density bridge are constructed; no isometry or dilation is assumed. -/
theorem pm_cptp_protocol_joint_key_abort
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
      P.continuousResourceError cutoff η (certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let state := CVQKD.Channels.mixedAttackedState n sourceParameter attack
  have hpos : Positive state := CVQKD.Channels.mixedAttackedState_positive n sourceParameter attack
  have htr : (trace (toTC state)).re ≤ 1 := by
    change realTrace state ≤ 1
    rw [CVQKD.Channels.mixedAttackedState_trace]
  have he : ofPositive (toTC state) hpos = state := by
    apply operator_injective
    rfl
  have hsec := actual_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, CVQKD.Channels.mixed_sourceReplacement_density] using hsec


/-- The same exact security bound for the literal native Gaussian-modulation
output, including both actual keys, the full transcript and all abort stages. -/
theorem pm_cptp_native_protocol_joint_key_abort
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
      P.continuousResourceError cutoff η (certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  rw [CVQKD.Channels.nativeActualFlaggedState_eq, CVQKD.Channels.nativeIdealFlaggedState_eq]
  exact pm_cptp_protocol_joint_key_abort P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hlen

end ReconciliationProtocol
end CVQKD.Integration

import CVQKD.HolevoScore.Kernel.Adapter
import CVQKD.HolevoScore.Kernel.Native
import CVQKD.HolevoScore.Kernel.Resource
import CVQKD.HolevoScore.Certificate

/-! Native score-protocol security from the actual score certificate. The
analytic Holevo cap is explicit in this modular statement; subsequent affine
and numerical specializations must discharge it. No component-tail or protocol
correspondence hypothesis is supplied by the caller. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore
open CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Components CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
  CVQKD.Parallel.Probability CVQKD.Security CVQKD.Integration CVQKD.Energy
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The actual certificate is constructed over the full complex comparison family. -/
theorem actual_score_continuous_resource
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.score.region n u P.tau →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n cutoff η (exponent n chiBar t)
      (amplitudeResourceError n cutoff η P.toKernel.test.radius (componentError t u))
      (P.toKernel.test.event) bobVariance (ofPositive ρ hρ) := by
  let cert := actualCertificates P.score P.score_psd P.score_nonzero n P.toKernel.four_le_n
    η hη0 hη1 t u chiBar ht hu hun P.A P.B P.tau hchi
  exact arbitraryProjectedReduction_sharp n P.toKernel.four_le_n cutoff η hη0 hη1 herr
    P.toKernel.test.event P.toKernel.test.measurable_event P.toKernel.test.invariant
    P.toKernel.test.radius P.toKernel.test.radius_pos P.toKernel.test.energy_bound
    (componentError t u) (exponent n chiBar t) cert ρ hρ htrace

/-- Complete strengthened theorem for both actual keys and unchanged abort. -/
theorem actual_score_protocol_joint_key_abort
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.score.region n u P.tau →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.toKernel.actualFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ)) -
      P.toKernel.idealFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ))‖ ≤
      amplitudeResourceError n cutoff η P.toKernel.test.radius (componentError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  exact KernelProtocol.subnormal_resource_joint_key_abort P.toKernel cutoff η hη0 hη1 herr
    (exponent n chiBar t)
    (amplitudeResourceError n cutoff η P.toKernel.test.radius (componentError t u)) ρ hρ htrace
    (actual_score_continuous_resource P cutoff η hη0 hη1 herr
      t u chiBar ht hu hun hchi ρ hρ htrace) p hp hash hh ell hcard εPA hε hlen

/-- The same result for arbitrary mixed CPTP block attacks. -/
theorem pm_cptp_score_protocol_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.score.region n u P.tau →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.toKernel.actualFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack) -
      P.toKernel.idealFlaggedKeyState p hash
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack)‖ ≤
      amplitudeResourceError n cutoff η P.toKernel.test.radius (componentError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let state := mixedTraceState n sourceParameter attack
  have hpos : Positive state := mixedTraceState_positive n sourceParameter attack
  have htr : (trace (toTC state)).re ≤ 1 := by
    change realTrace state ≤ 1
    rw [mixedTraceState_trace]
  have he : ofPositive (toTC state) hpos = state := by
    apply operator_injective
    rfl
  have hsec := actual_score_protocol_joint_key_abort P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (toTC state) hpos htr p hp hash hh ell hcard εPA hε hlen
  simpa only [he, state, mixedTraceState_density] using hsec


/-- Literal native prepare-and-measure output through the amplitude route. -/
theorem pm_cptp_native_score_protocol_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.score.region n u P.tau →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖CVQKD.HolevoScore.nativeActualFlaggedState P.toKernel sourceParameter attack p hash -
      CVQKD.HolevoScore.nativeIdealFlaggedState P.toKernel sourceParameter attack p hash‖ ≤
      amplitudeResourceError n cutoff η P.toKernel.test.radius (componentError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  rw [CVQKD.HolevoScore.nativeActualFlaggedState_eq, CVQKD.HolevoScore.nativeIdealFlaggedState_eq]
  exact pm_cptp_score_protocol_joint_key_abort P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hlen

end CVQKD.HolevoScore

import CVQKD.Benchmark.ConfidenceBound
import CVQKD.Benchmark.IdentityCovariance
import CVQKD.Benchmark.SecurityNumbers
import CVQKD.Benchmark.Leakage
import CVQKD.Security.ChannelSecurity

/-! An explicit security-parameter application of the unchanged native
Gaussian-modulation CPTP theorem. Codes and measurable deterministic decoders
are supplied through the existing protocol record. No claim about their honest
performance is a premise or conclusion of this theorem. -/
noncomputable section
open scoped ComplexOrder
open TopologicalSpace
namespace CVQKD.Benchmark
open CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction

variable {m : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol modes m verificationLength quantization V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem protocol_resourceError_eq (hrectangle : P.rectangle = rectangle) :
    P.continuousResourceError cutoff eta (CVQKD.Integration.certificateError thermalT confidenceU) =
      resourceError := by
  simp only [ReconciliationProtocol.continuousResourceError, ReconciliationProtocol.energyRadius,
    hrectangle, resourceError, qtail, energyRadius]

/-- Every supplied compatible protocol within the literal leakage budget is
secure for every whole-block CPTP attack in the existing infinite-dimensional
model. All confidence, tail and key-length inequalities are discharged here.
The norm is the unchanged trace-class norm on the full joint-key/abort output. -/
theorem native_joint_key_abort_security
    (hm : m ≤ syndromeBudget) (hrectangle : P.rectangle = rectangle)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → K) (hh : TwoUniversal p hash)
    (hcard : Fintype.card K = 2 ^ keyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 := by
  have hchi : ∀ Λ : CVQKD.Fock.ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      CVQKD.Parallel.Probability.componentParameters Λ ∈
        CVQKD.Parallel.Probability.confidenceSet modes confidenceU
          P.rectangle.lower P.rectangle.upper →
      CVQKD.Parallel.Probability.componentCovarianceHolevoBits Λ ≤ chiBar := by
    rw [hrectangle]
    exact confidence_holevo
  have hs := CVQKD.Integration.ReconciliationProtocol.pm_cptp_native_protocol_joint_key_abort
    P source attack cutoff eta eta_pos eta_lt_one errorBound_lt_one
    thermalT confidenceU chiBar thermalT_pos confidenceU_pos confidenceU_lt_half hchi
    p hp hash hh keyLength hcard epsilonPA epsilonPA_pos (key_length_inequality m hm)
  rw [protocol_resourceError_eq P hrectangle] at hs
  exact hs.trans totalSecurityError_le

/-- Literal syndrome length selected in the declared net-90-percent numerical
model. Only the fixed integer is used in this universal security theorem. -/
theorem native_joint_key_abort_security_fixed_leakage
    (P : ReconciliationProtocol modes syndromeLength verificationLength quantization V)
    (hrectangle : P.rectangle = rectangle)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → K) (hh : TwoUniversal p hash)
    (hcard : Fintype.card K = 2 ^ keyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  native_joint_key_abort_security P syndromeLength_le_budget hrectangle attack p hp hash hh hcard

/-- The same application also accepts a supplied protocol with less actual
syndrome leakage. Additional messages are governed by the unchanged interface. -/
theorem native_joint_key_abort_security_leakage_le
    (hm : m ≤ syndromeLength) (hrectangle : P.rectangle = rectangle)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → K) (hh : TwoUniversal p hash)
    (hcard : Fintype.card K = 2 ^ keyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  native_joint_key_abort_security P (hm.trans syndromeLength_le_budget)
    hrectangle attack p hp hash hh hcard

end CVQKD.Benchmark

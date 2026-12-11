import CVQKD.SecondSimplification.ProjectedProtocol
import CVQKD.Amplitude.Benchmark

/-! Existing certified numerical parameters through the new native endpoint.
Only old scalar facts are reused.  No old final security theorem is invoked,
and no Holevo integration or parameter optimization is performed here. -/
noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open TopologicalSpace
namespace CVQKD.Benchmark
open CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction CVQKD.Amplitude
  CVQKD.SecondSimplification
variable {m : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol modes m verificationLength quantization V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem projected_second_native_joint_key_abort_security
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
  have hlen := (key_length_inequality m hm).trans (keyBudget_ge_amplitude modes m verificationLength
    chiBar (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA thermalT)
  have hs := CVQKD.Integration.ReconciliationProtocol.pm_cptp_native_projected_second_protocol_joint_key_abort
    P source attack cutoff eta eta_pos eta_lt_one errorBound_lt_one
    thermalT confidenceU chiBar thermalT_pos confidenceU_pos confidenceU_lt_half hchi
    p hp hash hh keyLength hcard epsilonPA epsilonPA_pos hlen
  have hc := totalError_le_amplitude modes cutoff verificationLength eta energyRadius
    thermalT confidenceU epsilonPA deFinettiCoefficient_positive.le
  have ho := totalError_le_old modes cutoff verificationLength eta energyRadius
    thermalT confidenceU epsilonPA deFinettiCoefficient_positive.le thermalT_pos.le
  have hr : P.energyRadius = energyRadius := by
    simp only [ReconciliationProtocol.energyRadius, hrectangle, energyRadius]
  rw [hr] at hs
  exact hs.trans (hc.trans (ho.trans totalSecurityError_le))

theorem projected_second_native_joint_key_abort_security_fixed_leakage
    (P : ReconciliationProtocol modes syndromeLength verificationLength quantization V)
    (hrectangle : P.rectangle = rectangle)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → K) (hh : TwoUniversal p hash)
    (hcard : Fintype.card K = 2 ^ keyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  projected_second_native_joint_key_abort_security P syndromeLength_le_budget hrectangle attack p hp hash hh hcard

/-- The existing 20,200,000-bit conservative retuning, at unchanged source,
leakage, confidence and privacy-amplification parameters, through the new proof. -/
theorem projected_second_native_joint_key_abort_security_retuned
    (P : ReconciliationProtocol modes syndromeLength verificationLength quantization V)
    (hrectangle : P.rectangle = rectangle)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → K) (hh : TwoUniversal p hash)
    (hcard : Fintype.card K = 2 ^ amplitudeRetunedKeyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 := by
  have hchi : ∀ Λ : CVQKD.Fock.ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      CVQKD.Parallel.Probability.componentParameters Λ ∈
        CVQKD.Parallel.Probability.confidenceSet modes confidenceU
          P.rectangle.lower P.rectangle.upper →
      CVQKD.Parallel.Probability.componentCovarianceHolevoBits Λ ≤ chiBar := by
    rw [hrectangle]
    exact confidence_holevo
  have hlen := (amplitude_retuned_key_length_inequality syndromeLength syndromeLength_le_budget).trans
    (keyBudget_ge_amplitude modes syndromeLength verificationLength chiBar
      (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA (thermalT / 2))
  have hs := CVQKD.Integration.ReconciliationProtocol.pm_cptp_native_projected_second_protocol_joint_key_abort
    P source attack cutoff eta eta_pos eta_lt_one errorBound_lt_one
    (thermalT / 2) confidenceU chiBar (by norm_num [thermalT]) confidenceU_pos confidenceU_lt_half hchi
    p hp hash hh amplitudeRetunedKeyLength hcard epsilonPA epsilonPA_pos hlen
  have hc := totalError_le_amplitude modes cutoff verificationLength eta energyRadius
    (thermalT / 2) confidenceU epsilonPA deFinettiCoefficient_positive.le
  have ho := totalError_half_le_old modes cutoff verificationLength eta energyRadius
    thermalT confidenceU epsilonPA
  have hr : P.energyRadius = energyRadius := by
    simp only [ReconciliationProtocol.energyRadius, hrectangle, energyRadius]
  rw [hr] at hs
  exact hs.trans (hc.trans (ho.trans totalSecurityError_le))

end CVQKD.Benchmark

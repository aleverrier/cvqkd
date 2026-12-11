import CVQKD.Benchmark.ConfidenceBound
import CVQKD.Benchmark.IdentityCovariance
import CVQKD.Benchmark.SecurityNumbers
import CVQKD.Benchmark.Leakage
import CVQKD.Amplitude.Comparison

/-! The preserved benchmark rederived through the new amplitude endpoint.
All scalar inequalities are checked; no old security theorem is invoked. Codes and measurable deterministic decoders
are supplied through the existing protocol record. No claim about their honest
performance is a premise or conclusion of this theorem. -/
noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open TopologicalSpace
namespace CVQKD.Benchmark
open CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction CVQKD.Amplitude

variable {m : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol modes m verificationLength quantization V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Every supplied compatible protocol within the literal leakage budget is
secure for every whole-block CPTP attack in the existing infinite-dimensional
model. All confidence, tail and key-length inequalities are discharged here.
The norm is the unchanged trace-class norm on the full joint-key/abort output. -/
theorem amplitude_native_joint_key_abort_security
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
  have hs := CVQKD.Integration.ReconciliationProtocol.pm_cptp_native_amplitude_sharp_protocol_joint_key_abort
    P source attack cutoff eta eta_pos eta_lt_one errorBound_lt_one
    thermalT confidenceU chiBar thermalT_pos confidenceU_pos confidenceU_lt_half hchi
    p hp hash hh keyLength hcard epsilonPA epsilonPA_pos (key_length_inequality m hm)
  have hc := totalError_le_old modes cutoff verificationLength eta energyRadius
    thermalT confidenceU epsilonPA deFinettiCoefficient_positive.le thermalT_pos.le
  have hr : P.energyRadius = energyRadius := by
    simp only [ReconciliationProtocol.energyRadius, hrectangle, energyRadius]
  rw [hr] at hs
  exact hs.trans (hc.trans totalSecurityError_le)

/-- Literal syndrome length selected in the declared net-90-percent numerical
model. Only the fixed integer is used in this universal security theorem. -/
theorem amplitude_native_joint_key_abort_security_fixed_leakage
    (P : ReconciliationProtocol modes syndromeLength verificationLength quantization V)
    (hrectangle : P.rectangle = rectangle)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → K) (hh : TwoUniversal p hash)
    (hcard : Fintype.card K = 2 ^ keyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  amplitude_native_joint_key_abort_security P syndromeLength_le_budget hrectangle attack p hp hash hh hcard

/-- A modest explicit integer gain, avoiding a claim that the real budget
gain is itself an integer or a percentage improvement in the whole key rate. -/
def amplitudeRetunedKeyLength : ℕ := 20200000

theorem amplitude_retuning_gain_lower :
    (200000 : ℝ) ≤
      (4 * (1 - 1 / Real.sqrt 2) * Real.sqrt ((modes : ℝ) * thermalT) + thermalT / 2) /
        Real.log 2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hs : (220000 : ℝ) ≤ Real.sqrt ((modes : ℝ) * thermalT) := by
    apply Real.le_sqrt_of_sq_le
    norm_num [modes, thermalT]
  have hs2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hi : 1 / Real.sqrt 2 ≤ (3 / 4 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    linarith
  have hc : (1 : ℝ) ≤ 4 * (1 - 1 / Real.sqrt 2) := by linarith
  have hm := mul_le_mul hc hs (by norm_num : (0 : ℝ) ≤ 220000) (by linarith : 0 ≤ 4 * (1 - 1 / Real.sqrt 2))
  apply (le_div_iff₀ hp).mpr
  norm_num [thermalT] at *
  linarith

theorem amplitude_retuned_key_length_inequality (m : ℕ) (hm : m ≤ syndromeBudget) :
    (amplitudeRetunedKeyLength : ℝ) ≤
      2 * (modes : ℝ) - CVQKD.Integration.certificateExponent modes chiBar (thermalT / 2) -
      Real.logb 2 (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) -
      (m : ℝ) - (verificationLength : ℝ) - 2 * Real.logb 2 (1 / epsilonPA) := by
  have ho := key_length_inequality m hm
  have hg := realKeyBudget_half_gain modes m verificationLength chiBar
    (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA thermalT
  have hl := amplitude_retuning_gain_lower
  have hb : (keyLength : ℝ) ≤ realKeyBudget modes m verificationLength chiBar
      (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA thermalT := ho
  have hgain : (200000 : ℝ) ≤ realKeyBudget modes m verificationLength chiBar
      (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA (thermalT / 2) -
      realKeyBudget modes m verificationLength chiBar
      (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA thermalT := by
    rw [hg]
    exact hl
  have hfinal : (keyLength : ℝ) + 200000 ≤ realKeyBudget modes m verificationLength chiBar
      (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA (thermalT / 2) := by
    linarith only [hb, hgain]
  have he : (amplitudeRetunedKeyLength : ℝ) = (keyLength : ℝ) + 200000 := by
    norm_num [amplitudeRetunedKeyLength, keyLength]
  rw [he]
  exact hfinal

/-- An explicit 20,200,000-bit key with the original fixed leakage and all
actual security parameters, analysed at t=256 and u=256. No floor is rounded up. -/
theorem amplitude_native_joint_key_abort_security_retuned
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
  have hs := CVQKD.Integration.ReconciliationProtocol.pm_cptp_native_amplitude_sharp_protocol_joint_key_abort
    P source attack cutoff eta eta_pos eta_lt_one errorBound_lt_one
    (thermalT / 2) confidenceU chiBar (by norm_num [thermalT]) confidenceU_pos confidenceU_lt_half hchi
    p hp hash hh amplitudeRetunedKeyLength hcard epsilonPA epsilonPA_pos
    (amplitude_retuned_key_length_inequality syndromeLength syndromeLength_le_budget)
  have hc := totalError_half_le_old modes cutoff verificationLength eta energyRadius
    thermalT confidenceU epsilonPA
  have hr : P.energyRadius = energyRadius := by
    simp only [ReconciliationProtocol.energyRadius, hrectangle, energyRadius]
  rw [hr] at hs
  exact hs.trans (hc.trans totalSecurityError_le)

end CVQKD.Benchmark

import CVQKD.Holevo.ApplicationNumbers
import CVQKD.Parallel.Probability.ParameterEstimation

/-! Fully instantiated native amplitude security at the original moderate-loss
anchor. Codes and measurable deterministic decoders are supplied components.
No analytic certificate, tail, confidence or logarithmic budget is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open TopologicalSpace
namespace CVQKD.HolevoApplication
open JointHolevoPilot CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation
  CVQKD.Parallel.Extraction CVQKD.Amplitude

/-- Stable production name; the single existential witness remains shared. -/
theorem confidence_holevo (g : Fin 4 → ℝ)
    (hg : g ∈ confidenceSet modes confidenceU exactLower exactUpper) :
    scalarHolevo g ≤ chiBar := JointHolevoRefined.Bound405.confidence_holevo g hg

theorem component_confidence_holevo (Λ : CVQKD.Fock.ParameterMatrix)
    (hg : componentParameters Λ ∈ confidenceSet modes confidenceU exactLower exactUpper) :
    componentCovarianceHolevoBits Λ ≤ chiBar :=
  JointHolevoRefined.Bound405.component_confidence_holevo Λ hg

/-- The actual six-statistic theorem retains its original 12 exp(-127) error. -/
theorem false_acceptance (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ confidenceSet modes confidenceU exactLower exactUpper) :
    (actualRecordLaw modes Λ).real (gramAcceptance modes exactLower exactUpper) ≤
      12 * Real.exp (-127) :=
  actual_false_acceptance_bound modes confidenceU_pos confidenceU_lt_half
    exactLower exactUpper Λ hΛ hout

variable {m ell : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol modes m verificationLength quantization V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {Key F : Type*} [Fintype Key] [Fintype F] [DecidableEq Key] [Nonempty Key]

/-- Native joint Alice/Bob key and abort half trace distance at most 10^-10.
Only compatible supplied protocol/hash interfaces and the integer leakage-key
budget remain; every amplitude and scalar numerical premise is discharged. -/
theorem native_leakage_key_security
    (hrectangle : P.rectangle = rectangle)
    (hbudget : m + ell ≤ leakageKeyBudget)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2 ^ ell) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 := by
  have hchi : ∀ Λ : CVQKD.Fock.ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet modes confidenceU
        P.rectangle.lower P.rectangle.upper → componentCovarianceHolevoBits Λ ≤ chiBar := by
    rw [hrectangle]
    intro Λ _hΛ hg
    exact component_confidence_holevo Λ hg
  have hs := CVQKD.Integration.ReconciliationProtocol.pm_cptp_native_amplitude_sharp_protocol_joint_key_abort
    P source attack cutoff eta eta_pos eta_lt_one errorBound_lt_one thermalT confidenceU chiBar
    thermalT_pos confidenceU_pos confidenceU_lt_half hchi p hp hash hh ell hcard
    epsilonPA epsilonPA_pos (key_length_inequality m ell hbudget)
  have hr : P.energyRadius = energyRadius := by
    simp only [ReconciliationProtocol.energyRadius, hrectangle, energyRadius]
  rw [hr] at hs
  exact hs.trans totalSecurityError_le

/-- The requested round-number budget is a checked corollary of the stronger one. -/
theorem native_requested_budget_security
    (hrectangle : P.rectangle = rectangle)
    (hbudget : m + ell ≤ 158500000)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2 ^ ell) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  native_leakage_key_security P hrectangle (requested_budget_sufficient m ell hbudget)
    attack p hp hash hh hcard

/-- One positive-key integer example; nominal code performance is not a premise. -/
theorem native_fixed_leakage_security
    (P : ReconciliationProtocol modes syndromeLength verificationLength quantization V)
    (hrectangle : P.rectangle = rectangle)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2 ^ keyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  native_leakage_key_security P hrectangle example_budget.le attack p hp hash hh hcard

end CVQKD.HolevoApplication

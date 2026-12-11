import CVQKD.ThreeStatistic.RealSliceSecurity
import CVQKD.Holevo.ProjectedSecondApplication

/-! Transfer of the existing exact conservative moderate-loss integer budget.
No optimizer, decoder performance, acceptance probability or expected yield is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open TopologicalSpace
namespace CVQKD.ThreeStatistic.Application
open CVQKD.ThreeStatistic CVQKD.HolevoApplication JointHolevoPilot
  CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation
  CVQKD.Parallel.Extraction CVQKD.Amplitude

def rectangle3 : Rectangle3 where
  lower := measured exactLower
  upper := measured exactUpper
  consistent := measured_mono rectangle.consistent

theorem imaginary_interval_contains_zero : exactLower 3 ≤ 0 ∧ 0 ≤ exactUpper 3 := by
  have h := CVQKD.HolevoApplication.halfWidth_pos 3
  constructor <;> dsimp [exactLower, exactUpper, centre] <;> linarith

theorem confidence_holevo3 (g : Fin 4 → ℝ)
    (hg : g ∈ confidenceSet3 modes confidenceU rectangle3.lower rectangle3.upper) :
    scalarHolevo g ≤ chiBar :=
  (uniform_holevo_old_new_iff modes confidenceU exactLower exactUpper
    imaginary_interval_contains_zero.1 imaginary_interval_contains_zero.2 chiBar).mp
    CVQKD.HolevoApplication.confidence_holevo g hg

theorem component_confidence_holevo3 (Λ : CVQKD.Fock.ParameterMatrix)
    (hg : componentParameters Λ ∈ confidenceSet3 modes confidenceU rectangle3.lower rectangle3.upper) :
    componentCovarianceHolevoBits Λ ≤ chiBar := by
  rw [← scalarHolevo_component]
  exact confidence_holevo3 _ hg

theorem confidence3_nonempty :
    (confidenceSet3 modes confidenceU rectangle3.lower rectangle3.upper).Nonempty := by
  obtain ⟨g, hg⟩ := JointHolevoRefined.Bound405.confidence_nonempty
  exact ⟨g, confidence4_subset_confidence3 modes confidenceU exactLower exactUpper hg⟩

variable {m ell : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol3 modes m verificationLength quantization V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {Key F : Type*} [Fintype Key] [Fintype F] [DecidableEq Key] [Nonempty Key]

/-- Native joint Alice/Bob key and abort half trace distance at most 10^-10.
Only compatible supplied protocol/hash interfaces and the integer leakage-key
budget remain; every confidence and scalar numerical premise is discharged. -/
theorem three_statistic_native_leakage_key_security
    (hrectangle : P.rectangle = rectangle3)
    (hbudget : m + ell ≤ leakageKeyBudget)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2 ^ ell) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P.asLegacy source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P.asLegacy source attack p hash‖ ≤ 1 / 10 ^ 10 := by
  have hchi : ∀ Λ : CVQKD.Fock.ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet3 modes confidenceU
        P.rectangle.lower P.rectangle.upper → componentCovarianceHolevoBits Λ ≤ chiBar := by
    rw [hrectangle]
    intro Λ _hΛ hg
    exact component_confidence_holevo3 Λ hg
  have hlen := (key_length_inequality m ell hbudget).trans
    (CVQKD.SecondSimplification.keyBudget_ge_amplitude modes m verificationLength chiBar
      (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) epsilonPA thermalT)
  have hs := CVQKD.ThreeStatistic.pm_cptp_native_three_statistic_protocol_joint_key_abort
    P source attack cutoff eta eta_pos eta_lt_one errorBound_lt_one thermalT confidenceU chiBar
    thermalT_pos confidenceU_pos confidenceU_lt_half hchi p hp hash hh ell hcard
    epsilonPA epsilonPA_pos hlen
  have hr : P.asLegacy.energyRadius = energyRadius := by
    simp only [ReconciliationProtocol.energyRadius, Protocol3.asLegacy, Rectangle3.padded,
      hrectangle, rectangle3, measured, energyRadius]
    rfl
  rw [hr] at hs
  have hc := CVQKD.SecondSimplification.totalError_le_amplitude modes cutoff verificationLength
    eta energyRadius thermalT confidenceU epsilonPA deFinettiCoefficient_positive.le
  have hc3 : amplitudeResourceError modes cutoff eta energyRadius
      (componentError3 thermalT confidenceU) ≤
      amplitudeResourceError modes cutoff eta energyRadius
        (CVQKD.SecondSimplification.componentError thermalT confidenceU) := by
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (componentError3_le_componentError thermalT confidenceU) deFinettiCoefficient_positive.le)
    unfold amplitudeResourceError
    linarith
  have ht := hc.trans totalSecurityError_le
  linarith

/-- The requested round-number budget is a checked corollary of the stronger one. -/
theorem three_statistic_native_requested_budget_security
    (hrectangle : P.rectangle = rectangle3)
    (hbudget : m + ell ≤ 158500000)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2 ^ ell) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P.asLegacy source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P.asLegacy source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  three_statistic_native_leakage_key_security P hrectangle (requested_budget_sufficient m ell hbudget)
    attack p hp hash hh hcard

/-- One positive-key integer example; nominal code performance is not a premise. -/
theorem three_statistic_native_fixed_leakage_security
    (P : Protocol3 modes syndromeLength verificationLength quantization V)
    (hrectangle : P.rectangle = rectangle3)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2 ^ keyLength) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P.asLegacy source attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P.asLegacy source attack p hash‖ ≤ 1 / 10 ^ 10 :=
  three_statistic_native_leakage_key_security P hrectangle example_budget.le attack p hp hash hh hcard

end CVQKD.ThreeStatistic.Application

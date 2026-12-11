import CVQKD.HolevoScore.ApplicationNumbers
import CVQKD.Batched.Security
import CVQKD.Batched.Properties

/-! Concrete native score-protocol security at chiBar=0.372. The analytic
majorant, actual component tails and every numerical energy/frame/length
premise are discharged. Code, measurable decoder and independent universal
hash families remain ordinary supplied protocol interfaces. -/
noncomputable section
open scoped ComplexOrder
namespace CVQKD.Batched.Application
open CVQKD.HolevoScore CVQKD.HolevoScore.Application
open MeasureTheory TopologicalSpace CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Security CVQKD.Amplitude

variable {m ell : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol modes m verificationLength quantization V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {Key F : Type*} [Fintype Key] [Fintype F] [DecidableEq Key] [Nonempty Key]

/-- Native actual Alice/Bob keys, retained Eve/transcript and identical abort,
for every compatible supplied score protocol and every allowed mixed CPTP attack.
The only scalar premise is the displayed exact integer leakage-key budget. -/
theorem score_native_leakage_key_security
    (hscore : P.score = score) (hA : P.A = HolevoScore.Application.A) (hB : P.B = B) (htau : P.tau = tau)
    (hbudget : m+ell ≤ leakageKeyBudget)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2^ell) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.toKernel source attack p hash -
      Batched.nativeIdealFlaggedState P.toKernel source attack p hash‖ ≤ 1/10^10 := by
  have hchi : ∀ Λ : CVQKD.Fock.ParameterMatrix, (1-Λ*Λ.conjTranspose).PosDef →
      CVQKD.Parallel.Probability.componentParameters Λ ∈ P.score.region modes confidenceU P.tau →
        CVQKD.Parallel.Probability.componentCovarianceHolevoBits Λ ≤ chiBar := by
    rw [hscore, htau]
    intro Λ _hΛ hg
    exact component_cap Λ hg
  have hs := pm_cptp_native_score_protocol_joint_key_abort P source attack cutoff eta eta_pos eta_lt_one
    errorBound_lt_one thermalT confidenceU chiBar thermalT_pos confidenceU_pos confidenceU_lt_half hchi
    p hp hash hh ell hcard epsilonPA epsilonPA_pos (key_length_inequality m ell hbudget)
  have hr : P.toKernel.test.radius = energyRadius := by
    change (modes : ℝ)*(P.A+P.B) = (modes : ℝ)*(HolevoScore.Application.A+B)
    rw [hA,hB]
  rw [hr] at hs
  exact hs.trans totalSecurityError_le

/-- The requested 22,123,320-bit application at syndrome length 140,025,480.
This is a security statement, not an assertion of decoder success or yield. -/
theorem score_native_fixed_leakage_security
    (P : Protocol modes syndromeLength verificationLength quantization V)
    (hscore : P.score = score) (hA : P.A = HolevoScore.Application.A) (hB : P.B = B) (htau : P.tau = tau)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2^keyLength) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.toKernel source attack p hash -
      Batched.nativeIdealFlaggedState P.toKernel source attack p hash‖ ≤ 1/10^10 :=
  score_native_leakage_key_security P hscore hA hB htau example_budget.le attack p hp hash hh hcard

/-- Corollary P.1, both composable security and actual final-key correctness. -/
theorem corollary_P_1
    (hscore : P.score = score) (hA : P.A = HolevoScore.Application.A)
    (hB : P.B = B) (htau : P.tau = tau) (hbudget : m+ell ≤ leakageKeyBudget)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2^ell) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.toKernel source attack p hash -
      Batched.nativeIdealFlaggedState P.toKernel source attack p hash‖ ≤ 1/10^10 ∧
    outputMismatchMass P.toKernel (nativeActualFlaggedState P.toKernel source attack p hash) ≤
      (2 : ℝ)^(-(verificationLength : ℤ)) :=
  ⟨score_native_leakage_key_security P hscore hA hB htau hbudget attack p hp hash hh hcard,
    native_correctness P.toKernel source attack p hp hash⟩

/-- The concrete batched instance: 22,123,320 bits at m = 140,025,480. -/
theorem corollary_P_1_fixed
    (P : Protocol modes syndromeLength verificationLength quantization V)
    (hscore : P.score = score) (hA : P.A = HolevoScore.Application.A)
    (hB : P.B = B) (htau : P.tau = tau)
    (attack : CVQKD.Channels.BlockChannel modes E)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets modes → Key) (hh : TwoUniversal p hash)
    (hcard : Fintype.card Key = 2^keyLength) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.toKernel source attack p hash -
      Batched.nativeIdealFlaggedState P.toKernel source attack p hash‖ ≤ 1/10^10 ∧
    outputMismatchMass P.toKernel (nativeActualFlaggedState P.toKernel source attack p hash) ≤
      (2 : ℝ)^(-(verificationLength : ℤ)) :=
  corollary_P_1 P hscore hA hB htau example_budget.le attack p hp hash hh hcard

end CVQKD.Batched.Application

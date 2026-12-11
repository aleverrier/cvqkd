import CVQKD.HolevoScore.Application
import CVQKD.HolevoScore.Completeness
import CVQKD.HolevoScore.BenchmarkScalars

/-! Exact honest-completeness arithmetic, separate from arbitrary-attack secrecy
and from the unspecified decoder's unconditional failure probability. -/
noncomputable section
set_option maxRecDepth 30000
namespace CVQKD.HolevoScore.Application
open MeasureTheory CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation CVQKD.Components
open scoped ComplexOrder

theorem mean_eq_scalar : score.value honest = BenchmarkScalars.mean := by
  dsimp [score, BenchmarkWitness.score, honest, BenchmarkWitness.reference, Score.value,
    BenchmarkScalars.mean, BenchmarkScalars.seed0, BenchmarkScalars.seed1, BenchmarkScalars.seed2, BenchmarkScalars.seed3, BenchmarkScalars.v15, BenchmarkScalars.v16, BenchmarkScalars.v17, BenchmarkScalars.v18, BenchmarkScalars.v19, BenchmarkScalars.v20, BenchmarkScalars.v21, BenchmarkScalars.v4, BenchmarkScalars.v5, BenchmarkScalars.v6, BenchmarkScalars.v7]
  ring

theorem reconstruction_eq_scalar : reconstructionAllowance = BenchmarkScalars.reconstruction := by
  norm_num [reconstructionAllowance, Score.reconstructionAllowance, radialEnergyAllowance,
    correlationAllowance, score, BenchmarkWitness.score, quantization, A, B,
    BenchmarkScalars.reconstruction, BenchmarkScalars.v10, BenchmarkScalars.v13, BenchmarkScalars.v14, BenchmarkScalars.v22, BenchmarkScalars.v23, BenchmarkScalars.v24, BenchmarkScalars.v25, BenchmarkScalars.v26, BenchmarkScalars.v27, BenchmarkScalars.v28, BenchmarkScalars.v29, BenchmarkScalars.v30, BenchmarkScalars.v31, BenchmarkScalars.v32, BenchmarkScalars.v33, BenchmarkScalars.v34, BenchmarkScalars.v35, BenchmarkScalars.v36, BenchmarkScalars.v37, BenchmarkScalars.v38, BenchmarkScalars.v39, BenchmarkScalars.v40, BenchmarkScalars.v41, BenchmarkScalars.v42, BenchmarkScalars.v43, BenchmarkScalars.v44, BenchmarkScalars.v5, BenchmarkScalars.v6, BenchmarkScalars.v9]

  ring

theorem kappaPlus_eq_scalar : kappaPlus modes completenessV = BenchmarkScalars.kappaPlus := by
  norm_num [kappaPlus, modes, JointHolevoPilot.modes, completenessV,
    BenchmarkScalars.kappaPlus, BenchmarkScalars.v45, BenchmarkScalars.v46, BenchmarkScalars.v47, BenchmarkScalars.v48, BenchmarkScalars.v49, BenchmarkScalars.v50, BenchmarkScalars.v51, BenchmarkScalars.v52, BenchmarkScalars.v53, BenchmarkScalars.v54, BenchmarkScalars.v8]

  ring

theorem honestThreshold_eq_scalar : score.value honest*kappaPlus modes completenessV+
    reconstructionAllowance = BenchmarkScalars.honestThreshold := by
  rw [mean_eq_scalar,kappaPlus_eq_scalar,reconstruction_eq_scalar]
  dsimp [BenchmarkScalars.mean, BenchmarkScalars.kappaPlus, BenchmarkScalars.reconstruction, BenchmarkScalars.honestThreshold, BenchmarkScalars.seed0, BenchmarkScalars.seed1, BenchmarkScalars.seed2, BenchmarkScalars.seed3, BenchmarkScalars.v10, BenchmarkScalars.v13, BenchmarkScalars.v14, BenchmarkScalars.v15, BenchmarkScalars.v16, BenchmarkScalars.v17, BenchmarkScalars.v18, BenchmarkScalars.v19, BenchmarkScalars.v20, BenchmarkScalars.v21, BenchmarkScalars.v22, BenchmarkScalars.v23, BenchmarkScalars.v24, BenchmarkScalars.v25, BenchmarkScalars.v26, BenchmarkScalars.v27, BenchmarkScalars.v28, BenchmarkScalars.v29, BenchmarkScalars.v30, BenchmarkScalars.v31, BenchmarkScalars.v32, BenchmarkScalars.v33, BenchmarkScalars.v34, BenchmarkScalars.v35, BenchmarkScalars.v36, BenchmarkScalars.v37, BenchmarkScalars.v38, BenchmarkScalars.v39, BenchmarkScalars.v4, BenchmarkScalars.v40, BenchmarkScalars.v41, BenchmarkScalars.v42, BenchmarkScalars.v43, BenchmarkScalars.v44, BenchmarkScalars.v45, BenchmarkScalars.v46, BenchmarkScalars.v47, BenchmarkScalars.v48, BenchmarkScalars.v49, BenchmarkScalars.v5, BenchmarkScalars.v50, BenchmarkScalars.v51, BenchmarkScalars.v52, BenchmarkScalars.v53, BenchmarkScalars.v54, BenchmarkScalars.v6, BenchmarkScalars.v69, BenchmarkScalars.v7, BenchmarkScalars.v70, BenchmarkScalars.v8, BenchmarkScalars.v9]

theorem honestEnergyA_eq_scalar : honest 0*kappaPlus modes energyV = BenchmarkScalars.honestEnergyA := by
  dsimp [honest, BenchmarkWitness.reference, kappaPlus, modes, JointHolevoPilot.modes, energyV,
    BenchmarkScalars.honestEnergyA, BenchmarkScalars.seed0, BenchmarkScalars.v49, BenchmarkScalars.v60, BenchmarkScalars.v61, BenchmarkScalars.v62, BenchmarkScalars.v63, BenchmarkScalars.v64, BenchmarkScalars.v65, BenchmarkScalars.v66, BenchmarkScalars.v67, BenchmarkScalars.v68, BenchmarkScalars.v74, BenchmarkScalars.v8]
  ring

theorem honestEnergyB_eq_scalar : honest 1*kappaPlus modes energyV = BenchmarkScalars.honestEnergyB := by
  dsimp [honest, BenchmarkWitness.reference, kappaPlus, modes, JointHolevoPilot.modes, energyV,
    BenchmarkScalars.honestEnergyB, BenchmarkScalars.seed1, BenchmarkScalars.v49, BenchmarkScalars.v60, BenchmarkScalars.v61, BenchmarkScalars.v62, BenchmarkScalars.v63, BenchmarkScalars.v64, BenchmarkScalars.v65, BenchmarkScalars.v66, BenchmarkScalars.v67, BenchmarkScalars.v68, BenchmarkScalars.v75, BenchmarkScalars.v8]
  ring

theorem statisticalFailure_eq_scalar : Real.exp (-completenessV)+2*Real.exp (-energyV) =
    BenchmarkScalars.statisticalFailure := by
  dsimp [completenessV, energyV, BenchmarkScalars.statisticalFailure, BenchmarkScalars.v31, BenchmarkScalars.v82, BenchmarkScalars.v88, BenchmarkScalars.v89, BenchmarkScalars.v90]
  ring

theorem reconstruction_strict : reconstructionAllowance < (151355/1000000000 : ℝ) := by
  rw [reconstruction_eq_scalar]
  simpa only [show (151355/1000000000:ℝ) = 30271/200000000 by norm_num] using BenchmarkScalars.reconstruction_strict

theorem honest_threshold_strict : score.value honest*kappaPlus modes completenessV+
    reconstructionAllowance < (2958731967/250000000 : ℝ) := by
  rw [honestThreshold_eq_scalar]
  exact BenchmarkScalars.honestThreshold_strict

theorem honest_threshold : score.value honest*kappaPlus modes completenessV+
    reconstructionAllowance ≤ tau := honest_threshold_strict.le.trans (by norm_num [tau])

theorem honest_energy_A : honest 0*kappaPlus modes energyV ≤ A := by
  rw [honestEnergyA_eq_scalar]
  exact BenchmarkScalars.honestEnergyA_strict.le

theorem honest_energy_B : honest 1*kappaPlus modes energyV ≤ B := by
  rw [honestEnergyB_eq_scalar]
  exact BenchmarkScalars.honestEnergyB_strict.le

theorem statistical_failure_strict : Real.exp (-completenessV)+2*Real.exp (-energyV) <
    (832/1000000000 : ℝ) := by
  rw [statisticalFailure_eq_scalar]
  simpa only [show (832/1000000000:ℝ) = 13/15625000 by norm_num] using BenchmarkScalars.statisticalFailure_strict

variable {m : ℕ} {V : Type*} [Fintype V]
  (P : Protocol modes m verificationLength quantization V)

theorem honest_cap_conditions (Λ : CVQKD.Fock.ParameterMatrix)
    (hdesign : componentParameters Λ = honest) (hA : P.A = A) (hB : P.B = B) :
    kappaPlus modes 49*aliceVariance Λ ≤ P.A ∧ kappaPlus modes 49*bobVariance Λ ≤ P.B := by
  have ha : aliceVariance Λ = honest 0 := congrFun hdesign 0
  have hb : bobVariance Λ = honest 1 := congrFun hdesign 1
  rw [ha,hb,hA,hB]
  exact ⟨by simpa only [energyV, mul_comm] using honest_energy_A,
    by simpa only [energyV, mul_comm] using honest_energy_B⟩

/-- Gaussian statistical rejection bound with all fixed numerical premises
proved, uniform in the private raw target. No decoder-success conditioning. -/
theorem score_honest_statistical_failure
    (hscore : P.score = score) (hA : P.A = A) (hB : P.B = B) (htau : P.tau = tau)
    (Λ : CVQKD.Fock.ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    (hdesign : componentParameters Λ = honest) (z : RawTargets modes) :
    (actualRecordLaw modes Λ).real {p | P.statisticalFailure z p} ≤ (832/1000000000 : ℝ) := by
  have hc := honest_cap_conditions P Λ hdesign hA hB
  have h := P.actual_statistical_completeness_49 z Λ hΛ
    (by norm_num [completenessV] : 0 < completenessV) hc.1 hc.2 ?_
  · exact h.trans statistical_failure_strict.le
  · rw [hscore,hdesign,hA,hB,htau]
    exact honest_threshold

/-- Actual rejection adds the unconditional decoder failure on Bob's passing
branch; no claim about that failure probability is supplied by this theorem. -/
theorem score_honest_rejection
    (hscore : P.score = score) (hA : P.A = A) (hB : P.B = B) (htau : P.tau = tau)
    (Λ : CVQKD.Fock.ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    (hdesign : componentParameters Λ = honest) (z : RawTargets modes) (f : V) :
    (actualRecordLaw modes Λ).real {p | ¬P.accepted z f p} ≤
      (actualRecordLaw modes Λ).real {p | P.decodingFailure z p}+(832/1000000000 : ℝ) := by
  let := actualRecordLaw_probability modes modes_pos Λ hΛ
  have h := (measureReal_mono (μ := actualRecordLaw modes Λ) (P.rejection_subset z f)).trans
    (measureReal_union_le _ _)
  have hs := score_honest_statistical_failure P hscore hA hB htau Λ hΛ hdesign z
  linarith

end CVQKD.HolevoScore.Application

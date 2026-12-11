import CVQKD.HolevoScore.BenchmarkCertificate
import CVQKD.HolevoScore.MajorantGradient

/-! Exact correspondence between the generated rational interval graph and the
unchanged analytic tangent, followed by certified conservative rounding. -/
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace CVQKD.HolevoScore.BenchmarkWitness
open JointHolevoPilot

def reference : Fin 4 → ℝ := ![BenchmarkCertificate.alice, BenchmarkCertificate.bob,
  BenchmarkCertificate.realCorrelation, BenchmarkCertificate.imagCorrelation]

theorem reference_eq_honest : reference =
    ![2, 1+201*JointHolevoPilot.transmission/200, Real.sqrt (2*JointHolevoPilot.transmission), 0] := by
  ext j
  fin_cases j <;> norm_num [reference, BenchmarkCertificate.alice, BenchmarkCertificate.bob,
    BenchmarkCertificate.realCorrelation, BenchmarkCertificate.imagCorrelation,
    BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3,
    BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6,
    BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.transmission0, mul_comm]
  ring

theorem determinant_eq : CVQKD.HolevoScore.determinant reference = BenchmarkCertificate.determinant := by
  dsimp [CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v12, BenchmarkCertificate.v13, BenchmarkCertificate.alice, BenchmarkCertificate.determinant, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation]
  ring

theorem discriminant_eq : CVQKD.HolevoScore.discriminant reference = BenchmarkCertificate.discriminant := by
  dsimp [CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v14, BenchmarkCertificate.v15, BenchmarkCertificate.v16, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v20, BenchmarkCertificate.alice, BenchmarkCertificate.discriminant, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation]
  ring

theorem occupationFirst_eq : CVQKD.HolevoScore.occupationFirst reference = BenchmarkCertificate.occupationFirst := by
  dsimp [CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v14, BenchmarkCertificate.v15, BenchmarkCertificate.v16, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v20, BenchmarkCertificate.v21, BenchmarkCertificate.v22, BenchmarkCertificate.v23, BenchmarkCertificate.v24, BenchmarkCertificate.v25, BenchmarkCertificate.alice, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.occupationFirst, BenchmarkCertificate.realCorrelation]
  ring

theorem occupationSecond_eq : CVQKD.HolevoScore.occupationSecond reference = BenchmarkCertificate.occupationSecond := by
  dsimp [CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v14, BenchmarkCertificate.v15, BenchmarkCertificate.v16, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v20, BenchmarkCertificate.v26, BenchmarkCertificate.v27, BenchmarkCertificate.v28, BenchmarkCertificate.v29, BenchmarkCertificate.v30, BenchmarkCertificate.alice, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation, BenchmarkCertificate.occupationSecond]
  ring

theorem occupationConditional_eq : CVQKD.HolevoScore.occupationConditional reference = BenchmarkCertificate.occupationConditional := by
  dsimp [CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v12, BenchmarkCertificate.v13, BenchmarkCertificate.v31, BenchmarkCertificate.v32, BenchmarkCertificate.v33, BenchmarkCertificate.alice, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation, BenchmarkCertificate.occupationConditional]
  ring

theorem reference_strict : StrictPhysical reference := by
  have hy := BenchmarkCertificate.bob_bounds.1
  have ha := BenchmarkCertificate.strictA_pos
  have hb := BenchmarkCertificate.strictB_pos
  change 1 < reference 0 ∧ 1 < reference 1 ∧ reference 0 < determinant reference ∧
    reference 1 < determinant reference
  rw [determinant_eq]
  norm_num only [reference, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    BenchmarkCertificate.alice, BenchmarkCertificate.v1, div_one]
  dsimp [BenchmarkCertificate.strictA, BenchmarkCertificate.v187,
    BenchmarkCertificate.strictB, BenchmarkCertificate.v188] at ha hb
  change 0 < BenchmarkCertificate.determinant - BenchmarkCertificate.v1 at ha
  change 0 < BenchmarkCertificate.determinant - BenchmarkCertificate.bob at hb
  norm_num only [BenchmarkCertificate.v1, div_one] at ha
  exact ⟨by norm_num, by linarith, by linarith, by linarith⟩

theorem weightA_eq : (explicitGradient reference).mA = BenchmarkCertificate.weightA := by
  dsimp [explicitGradient, explicitNatsGradient, entropySlope, CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v12, BenchmarkCertificate.v13, BenchmarkCertificate.v14, BenchmarkCertificate.v15, BenchmarkCertificate.v16, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v20, BenchmarkCertificate.v21, BenchmarkCertificate.v22, BenchmarkCertificate.v23, BenchmarkCertificate.v24, BenchmarkCertificate.v25, BenchmarkCertificate.v26, BenchmarkCertificate.v27, BenchmarkCertificate.v28, BenchmarkCertificate.v29, BenchmarkCertificate.v30, BenchmarkCertificate.v31, BenchmarkCertificate.v32, BenchmarkCertificate.v33, BenchmarkCertificate.v34, BenchmarkCertificate.v37, BenchmarkCertificate.v48, BenchmarkCertificate.v49, BenchmarkCertificate.v50, BenchmarkCertificate.v53, BenchmarkCertificate.v63, BenchmarkCertificate.v64, BenchmarkCertificate.v65, BenchmarkCertificate.v68, BenchmarkCertificate.v78, BenchmarkCertificate.v79, BenchmarkCertificate.v80, BenchmarkCertificate.v81, BenchmarkCertificate.v82, BenchmarkCertificate.v83, BenchmarkCertificate.v84, BenchmarkCertificate.v85, BenchmarkCertificate.v86, BenchmarkCertificate.v87, BenchmarkCertificate.v88, BenchmarkCertificate.v89, BenchmarkCertificate.v90, BenchmarkCertificate.v91, BenchmarkCertificate.v92, BenchmarkCertificate.v93, BenchmarkCertificate.v94, BenchmarkCertificate.v95, BenchmarkCertificate.alice, BenchmarkCertificate.log40, BenchmarkCertificate.weightA, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation]
  ring

theorem weightB_eq : (explicitGradient reference).mB = BenchmarkCertificate.weightB := by
  dsimp [explicitGradient, explicitNatsGradient, entropySlope, CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v12, BenchmarkCertificate.v13, BenchmarkCertificate.v14, BenchmarkCertificate.v15, BenchmarkCertificate.v16, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v20, BenchmarkCertificate.v21, BenchmarkCertificate.v22, BenchmarkCertificate.v23, BenchmarkCertificate.v24, BenchmarkCertificate.v25, BenchmarkCertificate.v26, BenchmarkCertificate.v27, BenchmarkCertificate.v28, BenchmarkCertificate.v29, BenchmarkCertificate.v30, BenchmarkCertificate.v31, BenchmarkCertificate.v32, BenchmarkCertificate.v33, BenchmarkCertificate.v34, BenchmarkCertificate.v37, BenchmarkCertificate.v48, BenchmarkCertificate.v49, BenchmarkCertificate.v50, BenchmarkCertificate.v53, BenchmarkCertificate.v63, BenchmarkCertificate.v64, BenchmarkCertificate.v65, BenchmarkCertificate.v68, BenchmarkCertificate.v78, BenchmarkCertificate.v79, BenchmarkCertificate.v80, BenchmarkCertificate.v81, BenchmarkCertificate.v82, BenchmarkCertificate.v83, BenchmarkCertificate.v96, BenchmarkCertificate.v97, BenchmarkCertificate.v98, BenchmarkCertificate.v99, BenchmarkCertificate.v100, BenchmarkCertificate.v101, BenchmarkCertificate.v102, BenchmarkCertificate.v103, BenchmarkCertificate.v104, BenchmarkCertificate.v105, BenchmarkCertificate.v106, BenchmarkCertificate.v107, BenchmarkCertificate.v108, BenchmarkCertificate.v109, BenchmarkCertificate.v110, BenchmarkCertificate.v111, BenchmarkCertificate.alice, BenchmarkCertificate.log40, BenchmarkCertificate.weightB, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation]
  ring

theorem weightR_eq : (explicitGradient reference).qR = BenchmarkCertificate.weightR := by
  dsimp [explicitGradient, explicitNatsGradient, entropySlope, CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v12, BenchmarkCertificate.v13, BenchmarkCertificate.v14, BenchmarkCertificate.v15, BenchmarkCertificate.v16, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v20, BenchmarkCertificate.v21, BenchmarkCertificate.v22, BenchmarkCertificate.v23, BenchmarkCertificate.v24, BenchmarkCertificate.v25, BenchmarkCertificate.v26, BenchmarkCertificate.v27, BenchmarkCertificate.v28, BenchmarkCertificate.v29, BenchmarkCertificate.v30, BenchmarkCertificate.v31, BenchmarkCertificate.v32, BenchmarkCertificate.v33, BenchmarkCertificate.v34, BenchmarkCertificate.v37, BenchmarkCertificate.v39, BenchmarkCertificate.v48, BenchmarkCertificate.v49, BenchmarkCertificate.v50, BenchmarkCertificate.v53, BenchmarkCertificate.v63, BenchmarkCertificate.v64, BenchmarkCertificate.v65, BenchmarkCertificate.v68, BenchmarkCertificate.v78, BenchmarkCertificate.v79, BenchmarkCertificate.v112, BenchmarkCertificate.v113, BenchmarkCertificate.v114, BenchmarkCertificate.v115, BenchmarkCertificate.v116, BenchmarkCertificate.v117, BenchmarkCertificate.v118, BenchmarkCertificate.v119, BenchmarkCertificate.v120, BenchmarkCertificate.v121, BenchmarkCertificate.v122, BenchmarkCertificate.v123, BenchmarkCertificate.alice, BenchmarkCertificate.log40, BenchmarkCertificate.weightR, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation]
  ring

theorem weightI_eq : (explicitGradient reference).qI = BenchmarkCertificate.weightI := by
  dsimp [explicitGradient, explicitNatsGradient, entropySlope, CVQKD.HolevoScore.determinant, CVQKD.HolevoScore.corrSq, CVQKD.HolevoScore.discriminant, CVQKD.HolevoScore.occupationFirst, CVQKD.HolevoScore.occupationSecond, CVQKD.HolevoScore.occupationConditional, reference, BenchmarkCertificate.v1, BenchmarkCertificate.v2, BenchmarkCertificate.v3, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9, BenchmarkCertificate.bob, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v12, BenchmarkCertificate.v13, BenchmarkCertificate.v14, BenchmarkCertificate.v15, BenchmarkCertificate.v16, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v20, BenchmarkCertificate.v21, BenchmarkCertificate.v22, BenchmarkCertificate.v23, BenchmarkCertificate.v24, BenchmarkCertificate.v25, BenchmarkCertificate.v26, BenchmarkCertificate.v27, BenchmarkCertificate.v28, BenchmarkCertificate.v29, BenchmarkCertificate.v30, BenchmarkCertificate.v31, BenchmarkCertificate.v32, BenchmarkCertificate.v33, BenchmarkCertificate.v34, BenchmarkCertificate.v37, BenchmarkCertificate.v39, BenchmarkCertificate.v48, BenchmarkCertificate.v49, BenchmarkCertificate.v50, BenchmarkCertificate.v53, BenchmarkCertificate.v63, BenchmarkCertificate.v64, BenchmarkCertificate.v65, BenchmarkCertificate.v68, BenchmarkCertificate.v78, BenchmarkCertificate.v79, BenchmarkCertificate.v124, BenchmarkCertificate.v125, BenchmarkCertificate.v126, BenchmarkCertificate.v127, BenchmarkCertificate.v128, BenchmarkCertificate.v129, BenchmarkCertificate.v130, BenchmarkCertificate.v131, BenchmarkCertificate.v132, BenchmarkCertificate.v133, BenchmarkCertificate.v134, BenchmarkCertificate.v135, BenchmarkCertificate.alice, BenchmarkCertificate.log40, BenchmarkCertificate.weightI, BenchmarkCertificate.transmission0, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.realCorrelation]
  ring


theorem holevo_eq : scalarHolevo reference = BenchmarkCertificate.holevo := by
  rw [scalarHolevo_eq_occupations reference_strict.physical,
    occupationFirst_eq, occupationSecond_eq, occupationConditional_eq]
  dsimp [CVQKD.Parallel.Probability.bosonicEntropyNats, BenchmarkCertificate.holevo, BenchmarkCertificate.log40, BenchmarkCertificate.occupationConditional, BenchmarkCertificate.occupationFirst, BenchmarkCertificate.occupationSecond, BenchmarkCertificate.transmission0, BenchmarkCertificate.v1, BenchmarkCertificate.v10, BenchmarkCertificate.v11, BenchmarkCertificate.v12, BenchmarkCertificate.v13, BenchmarkCertificate.v136, BenchmarkCertificate.v137, BenchmarkCertificate.v138, BenchmarkCertificate.v139, BenchmarkCertificate.v14, BenchmarkCertificate.v140, BenchmarkCertificate.v141, BenchmarkCertificate.v142, BenchmarkCertificate.v143, BenchmarkCertificate.v144, BenchmarkCertificate.v145, BenchmarkCertificate.v146, BenchmarkCertificate.v147, BenchmarkCertificate.v148, BenchmarkCertificate.v149, BenchmarkCertificate.v15, BenchmarkCertificate.v150, BenchmarkCertificate.v151, BenchmarkCertificate.v152, BenchmarkCertificate.v153, BenchmarkCertificate.v154, BenchmarkCertificate.v155, BenchmarkCertificate.v156, BenchmarkCertificate.v157, BenchmarkCertificate.v158, BenchmarkCertificate.v159, BenchmarkCertificate.v16, BenchmarkCertificate.v160, BenchmarkCertificate.v17, BenchmarkCertificate.v18, BenchmarkCertificate.v19, BenchmarkCertificate.v2, BenchmarkCertificate.v20, BenchmarkCertificate.v21, BenchmarkCertificate.v22, BenchmarkCertificate.v23, BenchmarkCertificate.v24, BenchmarkCertificate.v25, BenchmarkCertificate.v26, BenchmarkCertificate.v27, BenchmarkCertificate.v28, BenchmarkCertificate.v29, BenchmarkCertificate.v3, BenchmarkCertificate.v30, BenchmarkCertificate.v31, BenchmarkCertificate.v32, BenchmarkCertificate.v33, BenchmarkCertificate.v4, BenchmarkCertificate.v5, BenchmarkCertificate.v6, BenchmarkCertificate.v7, BenchmarkCertificate.v8, BenchmarkCertificate.v9]
  ring

theorem intercept_eq : explicitIntercept reference = BenchmarkCertificate.intercept := by
  rw [explicitIntercept, holevo_eq]
  unfold Score.value
  rw [weightA_eq, weightB_eq, weightR_eq, weightI_eq]
  dsimp [reference, BenchmarkCertificate.alice, BenchmarkCertificate.bob, BenchmarkCertificate.holevo, BenchmarkCertificate.imagCorrelation, BenchmarkCertificate.intercept, BenchmarkCertificate.realCorrelation, BenchmarkCertificate.v161, BenchmarkCertificate.v162, BenchmarkCertificate.v163, BenchmarkCertificate.v164, BenchmarkCertificate.v165, BenchmarkCertificate.v166, BenchmarkCertificate.v167, BenchmarkCertificate.v168, BenchmarkCertificate.weightA, BenchmarkCertificate.weightB, BenchmarkCertificate.weightI, BenchmarkCertificate.weightR]

/-- Exact terminating-decimal score from the requested design. -/
def score : Score where
  mA := 3877561/1000000
  mB := 1104181/100000
  qR := -3109041/250000
  qI := 0

def intercept : ℝ := -5740919/500000

theorem score_psd : score.psd := by norm_num [score, Score.psd]
theorem score_nonzero : 0 < score.mA+score.mB := by norm_num [score]

theorem intercept_upward : explicitIntercept reference ≤ intercept := by
  rw [intercept_eq]
  have h := BenchmarkCertificate.roundIntercept_pos
  change 0 < BenchmarkCertificate.v185-BenchmarkCertificate.intercept at h
  dsimp [BenchmarkCertificate.v185,intercept] at *
  linarith

theorem score_dominates : (score.difference (explicitGradient reference)).psd := by
  have ha := BenchmarkCertificate.roundA_pos
  have hb := BenchmarkCertificate.roundB_pos
  have hd := BenchmarkCertificate.roundDeterminant_pos
  dsimp [Score.psd, Score.difference]
  rw [weightA_eq,weightB_eq,weightR_eq,weightI_eq]
  dsimp [BenchmarkCertificate.roundA, BenchmarkCertificate.roundB, BenchmarkCertificate.roundDeterminant, BenchmarkCertificate.v1, BenchmarkCertificate.v169, BenchmarkCertificate.v170, BenchmarkCertificate.v171, BenchmarkCertificate.v172, BenchmarkCertificate.v173, BenchmarkCertificate.v174, BenchmarkCertificate.v175, BenchmarkCertificate.v176, BenchmarkCertificate.v177, BenchmarkCertificate.v178, BenchmarkCertificate.v179, BenchmarkCertificate.v180, BenchmarkCertificate.v181, BenchmarkCertificate.v182, BenchmarkCertificate.v183, BenchmarkCertificate.v184, BenchmarkCertificate.v8] at ha hb hd
  dsimp [score, BenchmarkCertificate.weightA, BenchmarkCertificate.weightB,
    BenchmarkCertificate.weightR, BenchmarkCertificate.weightI]
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

/-- Fully instantiated global witness on the original full physical domain. -/
theorem global_bound {g : Fin 4 → ℝ}
    (hg : g ∈ CVQKD.Parallel.Probability.physicalParameters) :
    scalarHolevo g ≤ intercept+score.value g :=
  rounded_explicit_global_affine_majorant reference_strict score intercept
    intercept_upward score_dominates hg

end CVQKD.HolevoScore.BenchmarkWitness

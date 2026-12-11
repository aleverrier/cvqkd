import CVQKD.Benchmark.Parameters
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Nonvacuity of the actual confidence region and the exact source convention.
This identifies the comparison component at the honest covariance centre.
The native identity-channel law and its passing probability are separate results. -/
noncomputable section
open scoped ComplexOrder ComplexConjugate
namespace CVQKD.Benchmark
open CVQKD.Fock CVQKD.Components CVQKD.Parallel.Probability

def identityParameter : ParameterMatrix := Matrix.diagonal ![(source.val : ℂ), 0]

theorem identityParameter_defect :
    1 - identityParameter * identityParameter.conjTranspose =
      Matrix.diagonal ![((1 - source.val ^ 2 : ℝ) : ℂ), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [identityParameter, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.diagonal, source, map_ofNat]

theorem identityParameter_admissible :
    (1 - identityParameter * identityParameter.conjTranspose).PosDef := by
  rw [identityParameter_defect]
  apply Matrix.PosDef.diagonal
  intro j
  fin_cases j <;> norm_num [source]

theorem identityParameter_self_adjoint : identityParameter.conjTranspose = identityParameter := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [identityParameter, Matrix.conjTranspose_apply, Matrix.diagonal, source]

theorem identityParameter_leftCovariance :
    leftCovariance identityParameter = Matrix.diagonal ![(variance : ℂ), 1] := by
  rw [leftCovariance, identityParameter_defect]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, source, variance]

theorem identityParameter_rightCovariance :
    rightCovariance identityParameter = Matrix.diagonal ![(variance : ℂ), 1] := by
  simpa only [rightCovariance, leftCovariance, identityParameter_self_adjoint] using
    identityParameter_leftCovariance

/-- The literal component definitions give sA=sB=1/(1-lambda^2) and
c=lambda/(1-lambda^2), with a real correlation in the recorded convention. -/
theorem identityParameter_parameters : componentParameters identityParameter = centre := by
  have ha : aliceVariance identityParameter = variance := by
    rw [aliceVariance, identityParameter_leftCovariance]
    simp
  have hb : bobVariance identityParameter = variance := by
    rw [bobVariance, identityParameter_rightCovariance]
    simp
  have hc : recordedCorrelation identityParameter = (correlation : ℂ) := by
    rw [recordedCorrelation, crossCovariance, identityParameter_leftCovariance]
    norm_num [identityParameter, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal,
      source, variance, correlation, map_ofNat]
  ext j
  fin_cases j <;> simp [componentParameters, centre, ha, hb, hc]

theorem centre_six_positive (j : Fin 6) : 0 < sixForm j centre := by
  fin_cases j <;> dsimp [sixForm, centre] <;> norm_num [variance, correlation]

theorem centre_confidenceBands : confidenceBands modes confidenceU centre centre := by
  intro j
  have hv := centre_six_positive j
  have hminus : kappaMinus modes confidenceU ≤ 1 := by
    dsimp [kappaMinus]
    linarith [Real.sqrt_nonneg (2 * confidenceU / (modes : ℝ))]
  have hplus : 1 ≤ kappaPlus modes confidenceU := by
    dsimp [kappaPlus]
    have hq : 0 ≤ confidenceU / (modes : ℝ) := by norm_num [modes, confidenceU]
    linarith [Real.sqrt_nonneg (2 * confidenceU / (modes : ℝ))]
  constructor
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hminus hv.le
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hplus hv.le

/-- The region contains an actual admissible comparison component, not just
an abstract point satisfying a weaker scalar condition. -/
theorem identityParameter_mem_confidenceSet :
    componentParameters identityParameter ∈
      confidenceSet modes confidenceU rectangle.lower rectangle.upper := by
  refine ⟨componentParameters_mem_physical identityParameter identityParameter_admissible,
    centre, centre_mem_rectangle, ?_⟩
  rw [identityParameter_parameters]
  exact centre_confidenceBands

theorem confidenceSet_nonempty :
    (confidenceSet modes confidenceU rectangle.lower rectangle.upper).Nonempty :=
  ⟨componentParameters identityParameter, identityParameter_mem_confidenceSet⟩

end CVQKD.Benchmark

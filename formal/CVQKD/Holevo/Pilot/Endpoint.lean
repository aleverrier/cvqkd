import CVQKD.Holevo.Pilot.ScalarBounds
import CVQKD.Holevo.Pilot.Numerical

noncomputable section
namespace JointHolevoPilot
open CVQKD.Parallel.Probability

/-- A numerical upper bound is a proved conclusion, never an input hypothesis. -/
theorem rationalJoint_holevo (g : Fin 4 → ℝ) (hg : g ∈ rationalJoint) :
    scalarHolevo g ≤ (23 : ℝ) / 50 := by
  have h0 := physical_occupations_nonneg hg.1
  have hu := rationalJoint_occupations hg
  have hp := bosonicEntropy_monotone h0.1 (by norm_num : (0 : ℝ) ≤ 3804 / 10000) hu.1
  have hm := bosonicEntropy_monotone h0.2.1 (by norm_num : (0 : ℝ) ≤ 1451 / 100000) hu.2.1
  have hc := bosonicEntropy_monotone (by norm_num : (0 : ℝ) ≤ 2187 / 10000) h0.2.2 hu.2.2
  have hnum := Numerical.entropy_numerical_bound
  unfold scalarHolevo covarianceHolevoBits
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith

/-- The same bound covers P6, including every physical point obeying its six
simultaneous exact row constraints, whether or not a shared witness exists. -/
theorem jointOuter_holevo (g : Fin 4 → ℝ)
    (hg : g ∈ jointOuter modes confidenceU exactLower exactUpper) :
    scalarHolevo g ≤ (23 : ℝ) / 50 :=
  rationalJoint_holevo g (jointOuter_subset_rationalJoint hg)

/-- Literal scalar endpoint over the original shared-witness confidence set. -/
theorem confidence_holevo (g : Fin 4 → ℝ)
    (hg : g ∈ confidenceSet modes confidenceU exactLower exactUpper) :
    scalarHolevo g ≤ (23 : ℝ) / 50 :=
  jointOuter_holevo g
    (confidence_subset_jointOuter modes confidenceU_pos confidenceU_lt_half exactLower exactUpper hg)

/-- The production component Holevo requirement, with its bound discharged. -/
theorem component_confidence_holevo (Λ : CVQKD.Fock.ParameterMatrix)
    (hg : componentParameters Λ ∈ confidenceSet modes confidenceU exactLower exactUpper) :
    componentCovarianceHolevoBits Λ ≤ (23 : ℝ) / 50 := by
  rw [← scalarHolevo_component]
  exact confidence_holevo _ hg

theorem centre_physical : centre ∈ physicalParameters := by
  have ht := transmission_pos
  have htu := transmission_bounds.2
  have hs := Real.sq_sqrt (show 0 ≤ 2 * transmission by positivity)
  have hd : 0 ≤ 2 * centre 0 - 2 * centre 1 := by
    dsimp [centre]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · norm_num [centre]
  · dsimp [centre]
    linarith
  · rw [abs_of_nonneg hd]
    dsimp [centre]
    nlinarith

theorem centre_confidence : centre ∈ confidenceSet modes confidenceU exactLower exactUpper := by
  refine ⟨centre_physical, centre, centre_mem_rectangle, fun j => ?_⟩
  have hv := physical_six_nonneg centre_physical j
  have hminus : kappaMinus modes confidenceU ≤ 1 := by
    dsimp [kappaMinus]
    linarith [Real.sqrt_nonneg (2 * confidenceU / (modes : ℝ))]
  have hplus : 1 ≤ kappaPlus modes confidenceU := by
    dsimp [kappaPlus]
    have hq : 0 ≤ confidenceU / (modes : ℝ) := by norm_num [modes, confidenceU]
    linarith [Real.sqrt_nonneg (2 * confidenceU / (modes : ℝ))]
  exact ⟨by simpa using mul_le_mul_of_nonneg_right hminus hv,
    by simpa using mul_le_mul_of_nonneg_right hplus hv⟩

/-- Nonemptiness is a set-theoretic witness; no passing probability is inferred. -/
theorem confidence_nonempty : (confidenceSet modes confidenceU exactLower exactUpper).Nonempty :=
  ⟨centre, centre_confidence⟩

theorem rationalJoint_nonempty : rationalJoint.Nonempty :=
  ⟨centre, confidence_subset_rationalJoint centre_confidence⟩

theorem jointOuter_nonempty : (jointOuter modes confidenceU exactLower exactUpper).Nonempty :=
  ⟨centre, confidence_subset_jointOuter modes confidenceU_pos confidenceU_lt_half
    exactLower exactUpper centre_confidence⟩

end JointHolevoPilot

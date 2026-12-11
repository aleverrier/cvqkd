import CVQKD.Holevo.Refined.Numerical405
import CVQKD.Holevo.Pilot.Endpoint

noncomputable section
namespace JointHolevoRefined.Bound405
open JointHolevoPilot CVQKD.Parallel.Probability
open JointHolevoRefined.Numerical405

/-- Stronger endpoint at 81/200. All scalar, logarithmic and physical-domain
requirements are discharged; the desired bound is solely a conclusion. -/
theorem rationalJoint_holevo (g : Fin 4 → ℝ) (hg : g ∈ rationalJoint) :
    scalarHolevo g ≤ (81 : ℝ) / 200 := by
  have hmajor := entropy_majorant hg plusAdd plusSlope minusAdd minusSlope
    conditionalEntropyLower conditionalSlope plus_log_add plus_log_ratio minus_log_add
    minus_log_ratio conditional_entropy_lower conditional_slope_log conditional_slope_pos.le
  have hv := variance_bounds hg
  have hnum := affine_certificate (scalarD g) (g 0) (g 1)
    (by norm_num at hv ⊢; exact hv.1)
    (by norm_num at hv ⊢; exact hv.2.2.2) (discriminant_affine hg)
  rw [← plus_linear hg, ← minus_linear hg] at hnum
  rw [scalarHolevo_occupations]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  norm_num at hmajor hnum
  nlinarith only [hmajor, hnum]

/-- Exact original P6 at the exact unchanged benchmark. -/
theorem jointOuter_holevo (g : Fin 4 → ℝ)
    (hg : g ∈ jointOuter modes confidenceU exactLower exactUpper) :
    scalarHolevo g ≤ (81 : ℝ) / 200 :=
  rationalJoint_holevo g (jointOuter_subset_rationalJoint hg)

/-- Original confidence quantifiers, including the single shared witness. -/
theorem confidence_holevo (g : Fin 4 → ℝ)
    (hg : g ∈ confidenceSet modes confidenceU exactLower exactUpper) :
    scalarHolevo g ≤ (81 : ℝ) / 200 :=
  jointOuter_holevo g (confidence_subset_jointOuter modes confidenceU_pos confidenceU_lt_half
    exactLower exactUpper hg)

theorem component_confidence_holevo (Λ : CVQKD.Fock.ParameterMatrix)
    (hg : componentParameters Λ ∈ confidenceSet modes confidenceU exactLower exactUpper) :
    componentCovarianceHolevoBits Λ ≤ (81 : ℝ) / 200 := by
  rw [← scalarHolevo_component]
  exact confidence_holevo _ hg

/-- Reuse the already checked witness; no positive passing probability follows. -/
theorem jointOuter_nonempty : (jointOuter modes confidenceU exactLower exactUpper).Nonempty :=
  JointHolevoPilot.jointOuter_nonempty

theorem confidence_nonempty : (confidenceSet modes confidenceU exactLower exactUpper).Nonempty :=
  JointHolevoPilot.confidence_nonempty

end JointHolevoRefined.Bound405

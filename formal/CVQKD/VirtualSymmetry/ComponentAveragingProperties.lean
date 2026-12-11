import CVQKD.VirtualSymmetry.ComponentDomination

/-! Global masses and the collected finite-transfer premises obtained from
the original full component certificates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne

section TraceAverage
variable {P Y I : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure Y} [SFinite μ] [SFinite ν] [Fintype I] [DecidableEq I]

theorem integral_trace_average {f : P × Y → FiniteReference (I := I)}
    (hf : Integrable f (μ.prod ν)) :
    (∫ y, realTrace (∫ p, f (p,y) ∂μ) ∂ν) =
      ∫ z, realTrace (f z) ∂μ.prod ν := by
  change (∫ y, traceCLM (∫ p, f (p,y) ∂μ) ∂ν) = ∫ z, traceCLM (f z) ∂μ.prod ν
  rw [traceCLM.integral_comp_comm hf.integral_prod_right,
    ← integral_prod_symm _ hf, ← traceCLM.integral_comp_comm hf]

end TraceAverage

variable (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η δ b : ℝ}
  (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)}
include hn hη0 hη1

theorem thetaFull_mass_le_one (hA : MeasurableSet A) :
    (∫ z, realTrace (thetaFull n K η A z) ∂recordMeasure n) ≤ 1 := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hi := compressedComponentDensity_integrable_joint n hn K hη0 hη1 hA
  have ht : Integrable (fun p => realTrace (compressedComponentDensity n K A p.1 p.2))
      ((normalizedMeasure n η).prod (recordMeasure n)) := traceCLM.integrable_comp hi
  change (∫ z, realTrace (∫ Λ, compressedComponentDensity n K A Λ z ∂normalizedMeasure n η)
    ∂recordMeasure n) ≤ 1
  rw [integral_trace_average hi, integral_prod _ ht]
  calc
    _ ≤ ∫ _Λ : ParameterMatrix, (1 : ℝ) ∂normalizedMeasure n η :=
      integral_mono_ae ht.integral_prod_left (integrable_const 1)
        (compressedComponentDensity_mass_le_one_ae n hn K hη1 hA)
    _ = 1 := by simp

theorem thetaTildeFull_mass_le_one (cert : ComponentCertificates n η A δ b) :
    (∫ z, realTrace (thetaTildeFull n K cert z) ∂recordMeasure n) ≤ 1 := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hi := compressedWitness_integrable n K cert
  have ht : Integrable (fun p => realTrace (compressedWitness n K cert p.1 p.2))
      ((normalizedMeasure n η).prod (recordMeasure n)) := traceCLM.integrable_comp hi
  change (∫ z, realTrace (∫ Λ, compressedWitness n K cert Λ z ∂normalizedMeasure n η)
    ∂recordMeasure n) ≤ 1
  rw [integral_trace_average hi, integral_prod _ ht]
  calc
    _ ≤ ∫ _Λ : ParameterMatrix, (1 : ℝ) ∂normalizedMeasure n η :=
      integral_mono_ae ht.integral_prod_left (integrable_const 1) (compressedWitness_mass n K cert)
    _ = 1 := by simp

/-- Exactly the averaged-certificate premises for finite domination transfer.
The canonical state's comparison and mass are supplied by the independently
proved canonical-comparison theorems. -/
theorem averagedCertificate_transferPremises (hA : MeasurableSet A)
    (cert : ComponentCertificates n η A δ b) :
    AEStronglyMeasurable (thetaY n K η A) (volume : Measure (Outcome n)) ∧
    AEStronglyMeasurable (thetaTildeY n K cert) (volume : Measure (Outcome n)) ∧
    AEStronglyMeasurable (fun y => (2 : ℝ) ^ b • certificateReference n K cert y)
      (volume : Measure (Outcome n)) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (thetaY n K η A y)) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (thetaTildeY n K cert y)) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)), Positive ((2 : ℝ) ^ b • certificateReference n K cert y)) ∧
    Integrable (fun y => ‖thetaY n K η A y - thetaTildeY n K cert y‖)
      (volume : Measure (Outcome n)) ∧
    (∫ y, ‖thetaY n K η A y - thetaTildeY n K cert y‖ ∂volume) ≤ δ ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (thetaTildeY n K cert y) ≤ operator ((2 : ℝ) ^ b • certificateReference n K cert y)) := by
  refine ⟨(thetaY_integrable n hn K hη0 hη1 hA).aestronglyMeasurable,
    (thetaTildeY_integrable n hn K hη0 hη1 cert).aestronglyMeasurable,
    (certificateReference_integrable n hn K hη0 hη1 cert).aestronglyMeasurable.const_smul ((2 : ℝ) ^ b),
    thetaY_positive n hn K hη0 hη1 hA, thetaTildeY_positive n hn K hη0 hη1 cert,
    ?_, thetaY_error_integrable n hn K hη0 hη1 hA cert,
    thetaY_error_le n hn K hη0 hη1 hA cert, ?_⟩
  · exact (certificateReference_positive n hn K hη0 hη1 cert).mono fun _ h =>
      h.smul (Real.rpow_nonneg (by norm_num) _)
  · simpa only [map_smul] using thetaTildeY_domination n hn K hη0 hη1 cert

end CVQKD.VirtualSymmetry

import CVQKD.VirtualSymmetry.ComponentAveragingBase

/-! Averaging the full-component approximation after one fixed compression.
Both honest records are retained until the true X marginal is integrated. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne

variable (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η δ b : ℝ}
  (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)}
include hn hη0 hη1

theorem thetaFull_integrable (hA : MeasurableSet A) :
    Integrable (thetaFull n K η A) (recordMeasure n) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact (compressedComponentDensity_integrable_joint n hn K hη0 hη1 hA).integral_prod_right

theorem thetaFull_positive (A : Set (Records n)) (z : Records n) :
    Positive (thetaFull n K η A z) := by
  apply finite_integral_positive
    (compressedComponentDensity_integrable_parameter n hn K hη0 hη1 A z)
  exact Eventually.of_forall fun Λ => compressedComponentDensity_positive n K A Λ z

theorem thetaTildeFull_integrable (cert : ComponentCertificates n η A δ b) :
    Integrable (thetaTildeFull n K cert) (recordMeasure n) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact (compressedWitness_integrable n K cert).integral_prod_right

theorem thetaTildeFull_positive (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ z ∂recordMeasure n, Positive (thetaTildeFull n K cert z) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hp := ae_ae_of_ae_prod
    (measurePreserving_swap.quasiMeasurePreserving.ae (compressedWitness_positive n K cert))
  filter_upwards [(compressedWitness_integrable n K cert).prod_left_ae, hp] with z hz hpz
  exact finite_integral_positive hz hpz

theorem thetaY_integrable (hA : MeasurableSet A) :
    Integrable (thetaY n K η A) (volume : Measure (Outcome n)) :=
  (thetaFull_integrable n hn K hη0 hη1 hA).integral_prod_right

theorem thetaTildeY_integrable (cert : ComponentCertificates n η A δ b) :
    Integrable (thetaTildeY n K cert) (volume : Measure (Outcome n)) :=
  (thetaTildeFull_integrable n hn K hη0 hη1 cert).integral_prod_right

theorem thetaY_positive (hA : MeasurableSet A) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (thetaY n K η A y) := by
  filter_upwards [(thetaFull_integrable n hn K hη0 hη1 hA).prod_left_ae] with y hy
  exact finite_integral_positive hy
    (Eventually.of_forall fun x => thetaFull_positive n hn K hη0 hη1 A (x,y))

theorem thetaTildeY_positive (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (thetaTildeY n K cert y) := by
  have hp := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae
    (thetaTildeFull_positive n hn K hη0 hη1 cert))
  filter_upwards [(thetaTildeFull_integrable n hn K hη0 hη1 cert).prod_left_ae, hp] with y hy hpy
  exact finite_integral_positive hy hpy

theorem thetaTildeY_eq_parameter_marginal (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)), thetaTildeY n K cert y =
      ∫ Λ, compressedWitnessMarginal n K cert Λ y ∂normalizedMeasure n η := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact average_x_integral_swap_ae (compressedWitness_integrable n K cert)

theorem compressedWitnessMarginal_integrable (cert : ComponentCertificates n η A δ b) :
    Integrable (fun p : ParameterMatrix × Outcome n => compressedWitnessMarginal n K cert p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact (integrable_parameter_y_x (compressedWitness_integrable n K cert)).integral_prod_left

/-- The original component error remains unchanged by the fixed channel. -/
theorem compressedWitness_component_error (hA : MeasurableSet A)
    (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖compressedComponentDensity n K A Λ z - compressedWitness n K cert Λ z‖
        ∂recordMeasure n) ≤ δ := by
  let := normalizedMeasure_probability n hn hη0 hη1
  filter_upwards [cert.witness_integrable.prod_right_ae, cert.component_error] with Λ hi he
  have hc := componentDensity_integrable_records n hA Λ
  have hw : Integrable (compressedWitness n K cert Λ) (recordMeasure n) :=
    (photonCompressionCLM (ABModes n) K).integrable_comp hi
  apply le_trans (integral_mono_ae
    ((compressedComponentDensity_integrable_records n K hA Λ).sub hw).norm (hc.sub hi).norm ?_) he
  exact Eventually.of_forall fun z => photonCompressionCLM_norm_sub_le _ _ _ _

/-- Parameter averaging preserves the same integrated approximation budget. -/
theorem thetaFull_error_le (hA : MeasurableSet A)
    (cert : ComponentCertificates n η A δ b) :
    (∫ z, ‖thetaFull n K η A z - thetaTildeFull n K cert z‖ ∂recordMeasure n) ≤ δ := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hc := compressedComponentDensity_integrable_joint n hn K hη0 hη1 hA
  have hw := compressedWitness_integrable n K cert
  calc
    _ ≤ ∫ p, ‖compressedComponentDensity n K A p.1 p.2 - compressedWitness n K cert p.1 p.2‖
        ∂(normalizedMeasure n η).prod (recordMeasure n) := integral_norm_average_sub_le hc hw
    _ = ∫ Λ, ∫ z, ‖compressedComponentDensity n K A Λ z - compressedWitness n K cert Λ z‖
        ∂recordMeasure n ∂normalizedMeasure n η := integral_prod _ (hc.sub hw).norm
    _ ≤ ∫ _Λ, δ ∂normalizedMeasure n η :=
      integral_mono_ae (hc.sub hw).norm.integral_prod_left (integrable_const δ)
        (compressedWitness_component_error n hn K hη0 hη1 hA cert)
    _ = δ := by simp

theorem thetaY_error_integrable (hA : MeasurableSet A)
    (cert : ComponentCertificates n η A δ b) :
    Integrable (fun y => ‖thetaY n K η A y - thetaTildeY n K cert y‖)
      (volume : Measure (Outcome n)) :=
  ((thetaY_integrable n hn K hη0 hη1 hA).sub
    (thetaTildeY_integrable n hn K hη0 hη1 cert)).norm

/-- Taking the genuine X marginal contracts the full XY trace-norm error. -/
theorem thetaY_error_le (hA : MeasurableSet A)
    (cert : ComponentCertificates n η A δ b) :
    (∫ y, ‖thetaY n K η A y - thetaTildeY n K cert y‖ ∂volume) ≤ δ :=
  (integral_norm_average_sub_le (thetaFull_integrable n hn K hη0 hη1 hA)
    (thetaTildeFull_integrable n hn K hη0 hη1 cert)).trans
      (thetaFull_error_le n hn K hη0 hη1 hA cert)

theorem certificateReference_integrable (cert : ComponentCertificates n η A δ b) :
    Integrable (certificateReference n K cert) (volume : Measure (Outcome n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact finiteGaussianReference_integrable n cert.width_measurable cert.width_positive
    (compressedReference_measurable n K cert) (compressedReference_positive n K cert)
    (compressedReference_trace n K cert)

theorem certificateReference_positive (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (certificateReference n K cert y) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact finiteGaussianReference_positive n cert.width_measurable cert.width_positive
    (compressedReference_measurable n K cert) (compressedReference_positive n K cert)
    (compressedReference_trace n K cert)

theorem certificateReference_trace (cert : ComponentCertificates n η A δ b) :
    (∫ y, realTrace (certificateReference n K cert y) ∂volume) = 1 := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact finiteGaussianReference_trace n cert.width_measurable cert.width_positive
    (compressedReference_measurable n K cert) (compressedReference_positive n K cert)
    (compressedReference_trace n K cert)

end CVQKD.VirtualSymmetry

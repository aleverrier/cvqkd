import CVQKD.VirtualSymmetry.CanonicalComparisonNative
import CVQKD.VirtualSymmetry.GaussianReference

/-! Finite-copy integrals and compressed component certificates. Compression
is applied after the unchanged full coherent input and after full component
witnesses; every average below is a genuine finite-dimensional integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne

section Integration
variable {P X Y V I : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Fintype I] [DecidableEq I]

theorem finite_integral_positive {f : P → FiniteReference (I := I)}
    (hf : Integrable f μ) (hp : ∀ᵐ p ∂μ, Positive (f p)) :
    Positive (∫ p, f p ∂μ) := by
  have he := densityIntegral_comp (ContinuousLinearMap.id ℝ (FiniteReference (I := I))) hf hp
  simp only [ContinuousLinearMap.id_apply] at he
  have h := densityIntegral_positive hf hp
  rwa [he] at h

variable [SFinite μ] [SFinite ν] [SFinite κ]

omit [CompleteSpace V] in
/-- Averaging contracts the integrated norm of a difference, with constant one. -/
theorem integral_norm_average_sub_le {f g : P × Y → V}
    (hf : Integrable f (μ.prod κ)) (hg : Integrable g (μ.prod κ)) :
    (∫ y, ‖(∫ p, f (p,y) ∂μ) - ∫ p, g (p,y) ∂μ‖ ∂κ) ≤
      ∫ z, ‖f z - g z‖ ∂μ.prod κ := by
  have hfg : Integrable (fun z => ‖f z - g z‖) (μ.prod κ) := (hf.sub hg).norm
  calc
    _ ≤ ∫ y, ∫ p, ‖f (p,y) - g (p,y)‖ ∂μ ∂κ := by
      apply integral_mono_ae (hf.integral_prod_right.sub hg.integral_prod_right).norm
        hfg.integral_prod_right
      filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with y hfy hgy
      change ‖(∫ p, f (p,y) ∂μ) - ∫ p, g (p,y) ∂μ‖ ≤ _
      rw [← integral_sub hfy hgy]
      exact norm_integral_le_integral_norm _
    _ = _ := (integral_prod_symm _ hfg).symm

omit [NormedSpace ℝ V] [CompleteSpace V] in
/-- Reassociate the original parameter-X-Y joint field before taking X fibers. -/
theorem integrable_parameter_y_x {f : P × (X × Y) → V}
    (hf : Integrable f (μ.prod (ν.prod κ))) :
    Integrable (fun q : (P × Y) × X => f (q.1.1, (q.2, q.1.2)))
      ((μ.prod κ).prod ν) := by
  have hp := ((MeasurePreserving.id μ).prod
    (measurePreserving_swap (μ := κ) (ν := ν))).comp (measurePreserving_prodAssoc μ κ ν)
  exact hp.integrable_comp_of_integrable hf

omit [CompleteSpace V] in
/-- The true Y marginal and parameter averaging commute almost everywhere. -/
theorem average_x_integral_swap_ae {f : P × (X × Y) → V}
    (hf : Integrable f (μ.prod (ν.prod κ))) :
    ∀ᵐ y ∂κ,
      (∫ x, ∫ p, f (p,(x,y)) ∂μ ∂ν) = ∫ p, ∫ x, f (p,(x,y)) ∂ν ∂μ := by
  have ha : Integrable (fun q : (P × X) × Y => f (q.1.1, (q.1.2, q.2)))
      ((μ.prod ν).prod κ) :=
    (measurePreserving_prodAssoc μ ν κ).integrable_comp_of_integrable hf
  filter_upwards [ha.prod_left_ae] with y hy
  exact (integral_integral_swap hy).symm

end Integration

section Certificates
variable (n K : ℕ) {η δ b : ℝ} {A : Set (Records n)}

def compressedWitness (cert : ComponentCertificates n η A δ b)
    (Λ : ParameterMatrix) (z : Records n) : HermitianTC (ABFinite n K) :=
  photonCompressionCLM (ABModes n) K (cert.witness Λ z)

def compressedReference (cert : ComponentCertificates n η A δ b)
    (Λ : ParameterMatrix) : HermitianTC (ABFinite n K) :=
  photonCompressionCLM (ABModes n) K (cert.reference Λ)

def thetaFull (η : ℝ) (A : Set (Records n)) (z : Records n) : HermitianTC (ABFinite n K) :=
  ∫ Λ, compressedComponentDensity n K A Λ z ∂normalizedMeasure n η

def thetaTildeFull (cert : ComponentCertificates n η A δ b) (z : Records n) :
    HermitianTC (ABFinite n K) :=
  ∫ Λ, compressedWitness n K cert Λ z ∂normalizedMeasure n η

def thetaY (η : ℝ) (A : Set (Records n)) (y : Outcome n) : HermitianTC (ABFinite n K) :=
  ∫ x, thetaFull n K η A (x,y) ∂volume

def thetaTildeY (cert : ComponentCertificates n η A δ b) (y : Outcome n) :
    HermitianTC (ABFinite n K) := ∫ x, thetaTildeFull n K cert (x,y) ∂volume

def compressedWitnessMarginal (cert : ComponentCertificates n η A δ b)
    (Λ : ParameterMatrix) (y : Outcome n) : HermitianTC (ABFinite n K) :=
  ∫ x, compressedWitness n K cert Λ (x,y) ∂volume

def certificateReference (cert : ComponentCertificates n η A δ b) (y : Outcome n) :
    HermitianTC (ABFinite n K) :=
  finiteGaussianReference n cert.width (compressedReference n K cert) (normalizedMeasure n η) y

theorem compressedWitness_integrable (cert : ComponentCertificates n η A δ b) :
    Integrable (fun p : ParameterMatrix × Records n => compressedWitness n K cert p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) :=
  (photonCompressionCLM (ABModes n) K).integrable_comp cert.witness_integrable

theorem compressedWitness_positive (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ p ∂(normalizedMeasure n η).prod (recordMeasure n),
      Positive (compressedWitness n K cert p.1 p.2) :=
  cert.witness_positive.mono fun _ h => photonCompressionCLM_positive _ _ h

theorem compressedReference_measurable (cert : ComponentCertificates n η A δ b) :
    AEStronglyMeasurable (compressedReference n K cert) (normalizedMeasure n η) :=
  (photonCompressionCLM (ABModes n) K).continuous.comp_aestronglyMeasurable cert.reference_measurable

theorem compressedReference_positive (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ Λ ∂normalizedMeasure n η, Positive (compressedReference n K cert Λ) :=
  cert.reference_positive.mono fun _ h => photonCompressionCLM_positive _ _ h

theorem compressedReference_trace (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ Λ ∂normalizedMeasure n η, realTrace (compressedReference n K cert Λ) = 1 := by
  simpa only [compressedReference, photonCompressionCLM_trace] using cert.reference_trace

theorem compressedWitness_mass (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, realTrace (compressedWitness n K cert Λ z) ∂recordMeasure n) ≤ 1 := by
  simpa only [compressedWitness, photonCompressionCLM_trace] using cert.witness_mass

end Certificates
end CVQKD.VirtualSymmetry

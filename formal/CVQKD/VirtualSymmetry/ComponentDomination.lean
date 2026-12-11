import CVQKD.VirtualSymmetry.ComponentAveraging

/-! Actual component certificate domination survives fixed compression,
parameter averaging, and the true continuous X marginal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne

section ProductOrder
variable {P Y I : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure Y} [SFinite μ] [SFinite ν]
  [Fintype I] [DecidableEq I]

omit [SFinite μ] [DecidableEq I] in
/-- Strongly measurable representatives justify swapping the certificate's
almost-everywhere parameter and Y quantifiers. -/
theorem ae_operator_le_prod_of_ae_ae
    {f g : P × Y → FiniteReference (I := I)}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, operator (f (p,y)) ≤ operator (g (p,y))) :
    ∀ᵐ z ∂μ.prod ν, operator (f z) ≤ operator (g z) := by
  let : MeasurableSpace (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
    borel (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)
  let : BorelSpace (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) := ⟨rfl⟩
  have hfm := (operatorCLM (H := EuclideanSpace ℂ I)).continuous.comp_aestronglyMeasurable hf
  have hgm := (operatorCLM (H := EuclideanSpace ℂ I)).continuous.comp_aestronglyMeasurable hg
  have hm : MeasurableSet {z : P × Y | hfm.mk _ z ≤ hgm.mk _ z} :=
    measurableSet_le hfm.stronglyMeasurable_mk.measurable hgm.stronglyMeasurable_mk.measurable
  have hmk : ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, hfm.mk _ (p,y) ≤ hgm.mk _ (p,y) := by
    filter_upwards [h, ae_ae_of_ae_prod hfm.ae_eq_mk, ae_ae_of_ae_prod hgm.ae_eq_mk]
      with p hp hfp hgp
    filter_upwards [hp, hfp, hgp] with y hy hfy hgy
    exact hfy ▸ hgy ▸ hy
  have hp := (ae_prod_iff_ae_ae hm).mpr hmk
  filter_upwards [hp, hfm.ae_eq_mk, hgm.ae_eq_mk] with z hz hfz hgz
  exact hfz.symm ▸ hgz.symm ▸ hz

end ProductOrder

variable (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η δ b : ℝ}
  (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)}
include hn hη0 hη1

/-- The component's actual full-space Y marginal crosses the fixed channel
using the proved positive density-integral identity. -/
theorem compressedWitnessMarginal_domination
    (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (compressedWitnessMarginal n K cert Λ y) ≤
        ((2 : ℝ) ^ b * gaussianDensity n (cert.width Λ) y) •
          operator (compressedReference n K cert Λ) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  filter_upwards [cert.witness_integrable.prod_right_ae,
    ae_ae_of_ae_prod cert.witness_positive, cert.component_domination] with Λ hi hp hd
  have hpf := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hp)
  filter_upwards [hi.prod_left_ae, hpf, hd] with y hiy hpy hdy
  have he : photonCompressionCLM (ABModes n) K
      (densityIntegral (fun x => cert.witness Λ (x,y)) volume) =
        compressedWitnessMarginal n K cert Λ y := by
    rw [photonCompression_densityIntegral (ABModes n) K hiy hpy]
    exact finite_densityIntegral_eq_integral
      ((photonCompressionCLM (ABModes n) K).integrable_comp hiy)
      (hpy.mono fun _ h => photonCompressionCLM_positive _ _ h)
  have hdom : operator (densityIntegral (fun x => cert.witness Λ (x,y)) volume) ≤
      operator (((2 : ℝ) ^ b * gaussianDensity n (cert.width Λ) y) • cert.reference Λ) := by
    rw [map_smul]
    exact hdy
  have h := positiveMap_operator_mono (photonCompressionCLM (ABModes n) K).toLinearMap
    (fun _ h => photonCompressionCLM_positive _ _ h) hdom
  change operator (photonCompressionCLM (ABModes n) K
      (densityIntegral (fun x => cert.witness Λ (x,y)) volume)) ≤ _ at h
  rw [he, ContinuousLinearMap.coe_coe, map_smul, map_smul] at h
  exact h

theorem certificateReference_joint_integrable
    (cert : ComponentCertificates n η A δ b) :
    Integrable (fun p : ParameterMatrix × Outcome n =>
      gaussianDensity n (cert.width p.1) p.2 • compressedReference n K cert p.1)
      ((normalizedMeasure n η).prod volume) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact gaussian_reference_joint_integrable n cert.width_measurable cert.width_positive
    (compressedReference_measurable n K cert) (compressedReference_positive n K cert)
    (compressedReference_trace n K cert)

theorem compressedWitnessMarginal_domination_prod
    (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ p ∂(normalizedMeasure n η).prod (volume : Measure (Outcome n)),
      operator (compressedWitnessMarginal n K cert p.1 p.2) ≤
        (2 : ℝ) ^ b • operator
          (gaussianDensity n (cert.width p.1) p.2 • compressedReference n K cert p.1) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hm := (compressedWitnessMarginal_integrable n hn K hη0 hη1 cert).aestronglyMeasurable
  have hg := (certificateReference_joint_integrable n hn K hη0 hη1 cert).aestronglyMeasurable
  have h := ae_operator_le_prod_of_ae_ae hm (hg.const_smul ((2 : ℝ) ^ b))
    (show ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (compressedWitnessMarginal n K cert Λ y) ≤
        operator ((2 : ℝ) ^ b • (gaussianDensity n (cert.width Λ) y • compressedReference n K cert Λ))
      from by
        simpa only [map_smul, smul_smul] using
          compressedWitnessMarginal_domination n hn K hη0 hη1 cert)
  simpa only [Pi.smul_apply, map_smul] using h

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- The averaged witness's genuine Y marginal is bounded by the normalized
Gaussian reference with precisely the original certificate multiplier. -/
theorem thetaTildeY_domination (cert : ComponentCertificates n η A δ b) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (thetaTildeY n K cert y) ≤
        (2 : ℝ) ^ b • operator (certificateReference n K cert y) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hw := compressedWitnessMarginal_integrable n hn K hη0 hη1 cert
  have hg := certificateReference_joint_integrable n hn K hη0 hη1 cert
  have hd := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae
    (compressedWitnessMarginal_domination_prod n hn K hη0 hη1 cert))
  filter_upwards [thetaTildeY_eq_parameter_marginal n hn K hη0 hη1 cert,
    hw.prod_left_ae, hg.prod_left_ae, hd] with y hy hwy hgy hdy
  rw [hy]
  change operator (∫ Λ, compressedWitnessMarginal n K cert Λ y ∂normalizedMeasure n η) ≤
    (2 : ℝ) ^ b • operator (∫ Λ,
      gaussianDensity n (cert.width Λ) y • compressedReference n K cert Λ ∂normalizedMeasure n η)
  have hwi := (operatorCLM (H := ABFinite n K)).integrable_comp hwy
  have hgi := (operatorCLM (H := ABFinite n K)).integrable_comp hgy
  change operatorCLM (∫ Λ, compressedWitnessMarginal n K cert Λ y ∂normalizedMeasure n η) ≤
    (2 : ℝ) ^ b • operatorCLM (∫ Λ,
      gaussianDensity n (cert.width Λ) y • compressedReference n K cert Λ ∂normalizedMeasure n η)
  rw [← operatorCLM.integral_comp_comm hwy, ← operatorCLM.integral_comp_comm hgy,
    ← integral_smul]
  exact integral_mono_ae hwi (hgi.smul ((2 : ℝ) ^ b)) hdy

end CVQKD.VirtualSymmetry

import CVQKD.Amplitude.Lifting
import CVQKD.VirtualSymmetry.ComponentAveragingBase

/-! Full-copy positive marginal integration for coherent lifting. All
integrals in the noncomplete trace-class subtype use the established positive
density integral; ambient operator representatives justify product order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Reconciliation
  CVQKD.VirtualSymmetry ContinuousLinearMap
variable {P X Y H : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem ae_operator_order_product [SFinite κ] {f g : P × Y → HermitianTC H}
    (hf : AEStronglyMeasurable f (μ.prod κ)) (hg : AEStronglyMeasurable g (μ.prod κ))
    (h : ∀ᵐ p ∂μ, ∀ᵐ y ∂κ, operator (f (p,y)) ≤ operator (g (p,y))) :
    ∀ᵐ z ∂μ.prod κ, operator (f z) ≤ operator (g z) := by
  let : MeasurableSpace (H →L[ℂ] H) := borel _
  let : BorelSpace (H →L[ℂ] H) := ⟨rfl⟩
  have hfm := (operatorCLM (H := H)).continuous.comp_aestronglyMeasurable hf
  have hgm := (operatorCLM (H := H)).continuous.comp_aestronglyMeasurable hg
  have hm : MeasurableSet {z : P × Y | hfm.mk _ z ≤ hgm.mk _ z} := by
    have hm' := (isClosed_Ici : IsClosed (Set.Ici (0 : H →L[ℂ] H))).measurableSet.preimage
      (hgm.stronglyMeasurable_mk.sub hfm.stronglyMeasurable_mk).measurable
    change MeasurableSet {z : P × Y | 0 ≤ hgm.mk _ z - hfm.mk _ z} at hm'
    simpa only [sub_nonneg] using hm'
  have hmk : ∀ᵐ p ∂μ, ∀ᵐ y ∂κ, hfm.mk _ (p,y) ≤ hgm.mk _ (p,y) := by
    filter_upwards [h, ae_ae_of_ae_prod hfm.ae_eq_mk, ae_ae_of_ae_prod hgm.ae_eq_mk]
      with p hp hfp hgp
    filter_upwards [hp, hfp, hgp] with y hy hfy hgy
    exact hfy ▸ hgy ▸ hy
  have hp := (ae_prod_iff_ae_ae hm).mpr hmk
  filter_upwards [hp, hfm.ae_eq_mk, hgm.ae_eq_mk] with z hz hfz hgz
  exact hfz.symm ▸ hgz.symm ▸ hz

variable [SFinite μ] [SFinite ν] [SFinite κ]

theorem ae_swap_fibers {Q : P × Y → Prop} (h : ∀ᵐ z ∂μ.prod κ, Q z) :
    ∀ᵐ y ∂κ, ∀ᵐ p ∂μ, Q (p,y) :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae h)

theorem positive_average_x_swap_ae {f : P × (X × Y) → HermitianTC H}
    (hf : Integrable f (μ.prod (ν.prod κ)))
    (hp : ∀ᵐ z ∂μ.prod (ν.prod κ), Positive (f z)) :
    ∀ᵐ y ∂κ,
      densityIntegral (fun x => densityIntegral (fun p => f (p,(x,y))) μ) ν =
        densityIntegral (fun p => densityIntegral (fun x => f (p,(x,y))) ν) μ := by
  have ha := (measurePreserving_prodAssoc μ ν κ).integrable_comp_of_integrable hf
  have hpa := (measurePreserving_prodAssoc μ ν κ).quasiMeasurePreserving.ae hp
  have hpay := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hpa)
  filter_upwards [ha.prod_left_ae, hpay] with y hy hpy
  exact (densityIntegral_fubini_symm hy hpy).trans (densityIntegral_fubini hy hpy).symm

/-- A pointwise coherent order bound and each component's actual marginal
cap yield the full-copy marginal cap, with the same two scalar factors. -/
theorem averaged_marginal_domination {W : X × Y → HermitianTC H}
    {f : P × (X × Y) → HermitianTC H} {r : P × Y → HermitianTC H} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hW : Integrable W (ν.prod κ)) (hWp : ∀ᵐ z ∂ν.prod κ, Positive (W z))
    (hf : Integrable f (μ.prod (ν.prod κ)))
    (hfp : ∀ᵐ z ∂μ.prod (ν.prod κ), Positive (f z))
    (hr : Integrable r (μ.prod κ)) (hrp : ∀ᵐ z ∂μ.prod κ, Positive (r z))
    (hpoint : ∀ᵐ z ∂ν.prod κ, operator (W z) ≤
      c • operator (densityIntegral (fun p => f (p,z)) μ))
    (hcomp : ∀ᵐ p ∂μ, ∀ᵐ y ∂κ,
      operator (densityIntegral (fun x => f (p,(x,y))) ν) ≤ d • operator (r (p,y))) :
    ∀ᵐ y ∂κ, operator (densityIntegral (fun x => W (x,y)) ν) ≤
      (c*d) • operator (densityIntegral (fun p => r (p,y)) μ) := by
  let avg := fun z : X × Y => densityIntegral (fun p => f (p,z)) μ
  let marg := fun q : P × Y => densityIntegral (fun x => f (q.1,(x,q.2))) ν
  have hfps := measurePreserving_swap.quasiMeasurePreserving.ae hfp
  have havg : Integrable avg (ν.prod κ) := densityIntegral_fiber_integrable hf.swap hfps
  have havgp : ∀ᵐ z ∂ν.prod κ, Positive (avg z) := by
    filter_upwards [hf.prod_left_ae, ae_ae_of_ae_prod hfps] with z hz hpz
    exact densityIntegral_positive hz hpz
  have hreorder := ((MeasurePreserving.id μ).prod
    (measurePreserving_swap (μ := κ) (ν := ν))).comp (measurePreserving_prodAssoc μ κ ν)
  have hfm : Integrable (fun q : (P × Y) × X => f (q.1.1,(q.2,q.1.2)))
      ((μ.prod κ).prod ν) := integrable_parameter_y_x hf
  have hfmp := hreorder.quasiMeasurePreserving.ae hfp
  have hm : Integrable marg (μ.prod κ) := densityIntegral_fiber_integrable hfm hfmp
  have hmp : ∀ᵐ q ∂μ.prod κ, Positive (marg q) := by
    filter_upwards [hfm.prod_right_ae, ae_ae_of_ae_prod hfmp] with q hq hpq
    exact densityIntegral_positive hq hpq
  have hmd : ∀ᵐ q ∂μ.prod κ, operator (marg q) ≤ d • operator (r q) := by
    have hh : ∀ᵐ p ∂μ, ∀ᵐ y ∂κ, operator (marg (p,y)) ≤ operator (d • r (p,y)) := by
      simpa only [map_smul] using hcomp
    simpa only [Pi.smul_apply, map_smul] using ae_operator_order_product hm.1 (hr.1.const_smul d) hh
  filter_upwards [hW.prod_left_ae, ae_swap_fibers hWp, havg.prod_left_ae, ae_swap_fibers havgp,
    ae_swap_fibers hpoint, positive_average_x_swap_ae hf hfp,
    hm.prod_left_ae, ae_swap_fibers hmp, hr.prod_left_ae, ae_swap_fibers hrp, ae_swap_fibers hmd]
    with y hWy hWpy hay hapy hdy hswap hmy hmpy hry hrpy hmdy
  have h₁ := densityIntegral_operator_mono hWy (hay.smul c) hWpy
    (hapy.mono (fun _ h => h.smul hc)) (by simpa only [Pi.smul_apply, map_smul] using hdy)
  change operator (densityIntegral (fun x => W (x,y)) ν) ≤
    operator (densityIntegral (fun x => c • avg (x,y)) ν) at h₁
  rw [densityIntegral_smul hay hapy hc, map_smul] at h₁
  change operator (densityIntegral (fun x => W (x,y)) ν) ≤
    c • operator (densityIntegral (fun x => avg (x,y)) ν) at h₁
  change densityIntegral (fun x => avg (x,y)) ν = densityIntegral (fun p => marg (p,y)) μ at hswap
  rw [hswap] at h₁
  have h₂ := densityIntegral_operator_mono hmy (hry.smul d) hmpy
    (hrpy.mono (fun _ h => h.smul hd)) (by simpa only [Pi.smul_apply, map_smul] using hmdy)
  change operator (densityIntegral (fun p => marg (p,y)) μ) ≤
    operator (densityIntegral (fun p => d • r (p,y)) μ) at h₂
  rw [densityIntegral_smul hry hrpy hd, map_smul] at h₂
  exact h₁.trans (by simpa only [smul_smul] using smul_le_smul_of_nonneg_left h₂ hc)

end CVQKD.Amplitude

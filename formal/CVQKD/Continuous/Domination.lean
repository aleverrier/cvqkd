import CVQKD.Continuous.MeasurableFilter
import CVQKD.Continuous.StateIntegrals
import CVQKD.Continuous.ProductFilter
import CVQKD.Continuous.MassBound
import CVQKD.Continuous.IntegratedBound
import CVQKD.Finite.FilterDefect

/-! # Continuous-classical domination transfer on a fixed finite quantum register

The classical spaces carry arbitrary s-finite dominating measures. The witness
is an explicit measurable fiberwise filter; no classical discretisation,
pointwise mass bound, reference normalisation, or invertibility is assumed.
The joint unhalved trace-norm bound follows from the preserved finite filter
estimates and two applications of integrated Cauchy–Schwarz with actual masses.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CVQKD.Continuous
open MeasureTheory MeasureTheory.Measure Filter Matrix
namespace CVQKD.Continuous

variable {X Y n : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype n] [DecidableEq n] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Domination transfer for continuous classical records and fixed finite quantum
register, in density form with the unhalved integrated trace norm. -/
theorem dominationTransfer
    (ω : X × Y → HermitianMat n ℂ) (θ θtilde B : Y → HermitianMat n ℂ)
    (c δ : ℝ) (hc : 0 ≤ c) (_hδ : 0 ≤ δ)
    (hω : Integrable ω (μ.prod ν)) (hω0 : 0 ≤ᵐ[μ.prod ν] ω)
    (hmass : (∫ z, (ω z).trace ∂μ.prod ν) ≤ 1)
    (_hθmeas : AEStronglyMeasurable θ ν) (_htmeas : AEStronglyMeasurable θtilde ν)
    (hBmeas : AEStronglyMeasurable B ν)
    (_hθ0 : 0 ≤ᵐ[ν] θ) (_ht0 : 0 ≤ᵐ[ν] θtilde) (hB0 : 0 ≤ᵐ[ν] B)
    (hωθ : ∀ᵐ y ∂ν, (∫ x, ω (x,y) ∂μ) ≤ c • θ y)
    (hcloseInt : Integrable (fun y => (θ y - θtilde y).mat.traceNorm) ν)
    (hclose : (∫ y, (θ y - θtilde y).mat.traceNorm ∂ν) ≤ δ)
    (hθB : ∀ᵐ y ∂ν, θtilde y ≤ B y) :
    ∃ ωtilde : X × Y → HermitianMat n ℂ,
      Integrable ωtilde (μ.prod ν) ∧ (0 ≤ᵐ[μ.prod ν] ωtilde) ∧
      (∫ z, (ωtilde z).trace ∂μ.prod ν) ≤ 1 ∧
      (∀ᵐ y ∂ν, (∫ x, ωtilde (x,y) ∂μ) ≤ c • B y) ∧
      Integrable (fun z => (ω z - ωtilde z).mat.traceNorm) (μ.prod ν) ∧
      (∫ z, (ω z - ωtilde z).mat.traceNorm ∂μ.prod ν) ≤ 2 * Real.sqrt (c * δ) := by
  -- The finite defect construction is applied to the genuine marginal a.e.
  let w : Y → HermitianMat n ℂ := fun y => ∫ x, ω (x,y) ∂μ
  let A : Y → HermitianMat n ℂ := fun y => c • B y
  let D : Y → HermitianMat n ℂ := fun y => (w y - A y)⁺
  let S : Y → HermitianMat n ℂ := fun y => A y + D y
  let L : Y → Matrix n n ℂ := fun y => canonicalFilter (A y) (S y)
  have hwInt : Integrable w ν := hω.integral_prod_right
  have hw0 : 0 ≤ᵐ[ν] w := by
    have hslice := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hω0)
    filter_upwards [hslice] with y hy
    exact integral_nonneg_of_ae hy
  have hAm : AEStronglyMeasurable A ν := hBmeas.const_smul c
  have hDm : AEStronglyMeasurable D ν :=
    continuous_posPart.comp_aestronglyMeasurable (hwInt.aestronglyMeasurable.sub hAm)
  have hLm : AEStronglyMeasurable L ν :=
    aestronglyMeasurable_canonicalFilter hAm (hAm.add hDm)
  have hAf : ∀ᵐ y ∂ν, 0 ≤ A y := hB0.mono (fun y hy => smul_nonneg hc hy)
  have hDom : ∀ y, w y ≤ S y ∧ A y ≤ S y :=
    fun y => CVQKD.Finite.defect_envelope_dominates (w y) (A y)
  have hLf : ∀ᵐ y ∂ν, star (L y) * L y ≤ 1 ∧
      L y * CFC.sqrt (S y).mat = CFC.sqrt (A y).mat := by
    filter_upwards [hAf] with y hy
    exact canonicalFilter_spec (A y) (S y) hy (hDom y).2
  have hL : ∀ᵐ y ∂ν, star (L y) * L y ≤ 1 := hLf.mono (fun _ h => h.1)
  have hD0 : ∀ y, 0 ≤ (D y).trace := fun y =>
    HermitianMat.trace_nonneg (HermitianMat.posPart_nonneg _)
  have hDefect : ∀ᵐ y ∂ν, (D y).trace ≤ c * (θ y - θtilde y).mat.traceNorm := by
    filter_upwards [hωθ, hθB] with y hy hz
    exact CVQKD.Finite.defect_trace_le (w y) (θ y) (θtilde y) (B y) c
      (θ y - θtilde y).mat.traceNorm hc hy hz le_rfl
  have hDInt : Integrable (fun y => (D y).trace) ν := by
    apply (hcloseInt.const_mul c).mono' (continuous_trace.comp_aestronglyMeasurable hDm)
    filter_upwards [hDefect] with y hy
    simpa only [Real.norm_of_nonneg (hD0 y)] using hy
  have hDerr : (∫ y, (D y).trace ∂ν) ≤ c * δ := by
    calc
      _ ≤ ∫ y, c * (θ y - θtilde y).mat.traceNorm ∂ν :=
        integral_mono_ae hDInt (hcloseInt.const_mul c) hDefect
      _ = c * ∫ y, (θ y - θtilde y).mat.traceNorm ∂ν := integral_const_mul _ _
      _ ≤ c * δ := mul_le_mul_of_nonneg_left hclose hc
  -- This single explicit filter acts on the full joint density.
  let ωtilde : X × Y → HermitianMat n ℂ := fun z => (ω z).conj (L z.2)
  obtain ⟨hwi, hwpos, hwtr⟩ := product_contraction_properties hω hω0 hLm hL
  have hwimass : (∫ z, (ωtilde z).trace ∂μ.prod ν) ≤ 1 :=
    (integral_mono_ae (integrable_trace hwi) (integrable_trace hω) hwtr).trans hmass
  have hwmarg : ∀ᵐ y ∂ν, (∫ x, ωtilde (x,y) ∂μ) ≤ c • B y := by
    filter_upwards [filter_marginal_eq hω L, hAf, hLf] with y hy hAy hLy
    change (∫ x, (ω (x,y)).conj (L y) ∂μ) ≤ A y
    rw [hy]
    have heq : (S y).conj (L y) = A y := by
      apply Subtype.ext
      exact CVQKD.sqrt_factor_congruence hAy (hAy.trans (hDom y).2) hLy.2
    exact (HermitianMat.conj_mono (M := L y) (hDom y).1).trans_eq heq
  -- First establish integrability, then retain local mass in the sharp estimate.
  let e : X × Y → ℝ := fun z => ((ω z).conj (1 - L z.2)).trace
  obtain ⟨hei, he0, _⟩ := product_error_properties hω hω0 hLm hL
  let f : X × Y → ℝ := fun z => (ω z - ωtilde z).mat.traceNorm
  have hfi : Integrable f (μ.prod ν) :=
    integrable_disturbance_field hω hω0 hLm.comp_snd (quasiMeasurePreserving_snd.ae hL)
  have hmInt : Integrable (fun y => (w y).trace) ν := integrable_trace hwInt
  have hm0 : 0 ≤ᵐ[ν] (fun y => (w y).trace) := hw0.mono (fun _ h => HermitianMat.trace_nonneg h)
  have hmtotal : (∫ y, (w y).trace ∂ν) ≤ 1 := by
    rw [← trace_integral hwInt]
    change (∫ y, ∫ x, ω (x,y) ∂μ ∂ν).trace ≤ 1
    rw [← integral_prod_symm ω hω, trace_integral hω]
    exact hmass
  have hωslice : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ ω (x,y) :=
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hω0)
  have helocal : ∀ᵐ y ∂ν, (∫ x, e (x,y) ∂μ) ≤ (D y).trace := by
    filter_upwards [error_marginal_eq hω L, hAf, hLf] with y hy hAy hLy
    change (∫ x, ((ω (x,y)).conj (1 - L y)).trace ∂μ) ≤ (D y).trace
    rw [hy]
    have hord := HermitianMat.conj_mono (M := 1 - L y) (hDom y).1
    have htr := Matrix.PosSemidef.trace_mono (show
      ((w y).conj (1 - L y)).mat ≤ ((S y).conj (1 - L y)).mat from hord)
    have htrre := (RCLike.le_iff_re_im.mp htr).1
    have herr := CVQKD.sqrt_factor_error_trace_le hAy (hDom y).2 hLy.2
    have hSD : (S y).mat - (A y).mat = (D y).mat := by
      change (A y + D y).mat - (A y).mat = (D y).mat
      simp only [HermitianMat.mat_add, add_sub_cancel_left]
    have herr' : ((S y).conj (1 - L y)).trace ≤ (D y).trace := by
      change ((1 - L y) * (S y).mat * (1 - L y).conjTranspose).trace.re ≤ (D y).mat.trace.re
      calc
        _ ≤ ((S y).mat - (A y).mat).trace.re := herr
        _ = _ := congrArg (fun M : Matrix n n ℂ => M.trace.re) hSD
    exact htrre.trans herr'
  -- Cauchy–Schwarz on X retains m(y); the final application integrates over Y.
  have hlocal : ∀ᵐ y ∂ν, (∫ x, f (x,y) ∂μ) ≤
      2 * Real.sqrt ((w y).trace * (D y).trace) := by
    filter_upwards [hωslice, hL, hω.prod_left_ae, hei.prod_left_ae,
      he0 |> measurePreserving_swap.quasiMeasurePreserving.ae |> ae_ae_of_ae_prod,
      hfi.prod_left_ae, helocal] with y hωy hLy hωiy heiy he0y hfiy hely
    have hmyi := integrable_trace hωiy
    have hm0y : ∀ᵐ x ∂μ, 0 ≤ (ω (x,y)).trace :=
      hωy.mono (fun _ h => HermitianMat.trace_nonneg h)
    have hpoint : ∀ᵐ x ∂μ, f (x,y) ≤ 2 * Real.sqrt ((ω (x,y)).trace * e (x,y)) := by
      filter_upwards [hωy] with x hx
      have h := filter_disturbance_le_mass (HermitianMat.zero_le_iff.mp hx) hLy
      have h' : f (x,y) ≤ 2 * (Real.sqrt (e (x,y)) * Real.sqrt (ω (x,y)).trace) := h
      calc
        f (x,y) ≤ _ := h'
        _ = 2 * Real.sqrt ((ω (x,y)).trace * e (x,y)) := by
          rw [Real.sqrt_mul (HermitianMat.trace_nonneg hx), mul_comm (Real.sqrt (e (x,y)))]
    have hb := (integrated_disturbance_mass_bound hmyi heiy hm0y he0y
      hfiy.aestronglyMeasurable (Eventually.of_forall (fun x => Matrix.traceNorm_nonneg _)) hpoint).2
    have hmy : (∫ x, (ω (x,y)).trace ∂μ) = (w y).trace := (trace_integral hωiy).symm
    rw [hmy] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hely (integral_nonneg_of_ae hωy |> HermitianMat.trace_nonneg)))
        (by norm_num))
  have hfinal := product_disturbance_bound hmInt hDInt hm0 (Eventually.of_forall hD0)
    hfi.aestronglyMeasurable
    (Eventually.of_forall (fun y => Eventually.of_forall (fun x => Matrix.traceNorm_nonneg _)))
    hfi.prod_left_ae hlocal hmtotal hDerr
  exact ⟨ωtilde, hwi, hwpos, hwimass, hwmarg, hfinal.1, hfinal.2⟩

end CVQKD.Continuous

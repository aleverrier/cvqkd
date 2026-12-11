import CVQKD.SecondSimplification.TraceNormCompleteness

/-! Ordinary Bochner integration in the completed, genuine Hermitian trace
norm. The existing total positive integral is identified only on its proved
integrable positive domain; its exceptional-input convention is unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

theorem densityIntegral_eq_bochner {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    densityIntegral f μ = ∫ x, f x ∂μ := by
  apply operator_injective
  rw [densityIntegral_operator hf hp]
  exact operatorCLM.integral_comp_comm hf

/-- Parameter measurability now follows directly from the Bochner integral,
without rebuilding positive square-root column approximations. -/
theorem densityIntegral_measurable_right
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hm : AEStronglyMeasurable f (μ.prod ν))
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Positive (f (x,y))) :
    AEStronglyMeasurable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  apply hm.integral_prod_right'.congr
  filter_upwards [hi, hp] with x hx hpx
  exact (densityIntegral_eq_bochner hx hpx).symm

theorem densityIntegral_integrable_right [SFinite μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hf : Integrable f (μ.prod ν)) (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    Integrable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  apply hf.integral_prod_left.congr
  filter_upwards [hf.prod_right_ae, ae_ae_of_ae_prod hp] with x hx hpx
  exact (densityIntegral_eq_bochner hx hpx).symm

theorem densityIntegral_fubini [SFinite μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hf : Integrable f (μ.prod ν)) (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    densityIntegral f (μ.prod ν) =
      densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  have hpa := ae_ae_of_ae_prod hp
  have he : (fun x => ∫ y, f (x,y) ∂ν) =ᵐ[μ]
      (fun x => densityIntegral (fun y => f (x,y)) ν) := by
    filter_upwards [hf.prod_right_ae, hpa] with x hx hpx
    exact (densityIntegral_eq_bochner hx hpx).symm
  have hi := hf.integral_prod_left.congr he
  have hpos : ∀ᵐ x ∂μ, Positive (densityIntegral (fun y => f (x,y)) ν) := by
    filter_upwards [hf.prod_right_ae, hpa] with x hx hpx
    exact densityIntegral_positive hx hpx
  rw [densityIntegral_eq_bochner hf hp, densityIntegral_eq_bochner hi hpos,
    integral_prod f hf]
  exact integral_congr_ae he

/-- Trace-norm continuous positive maps commute with the positive density
integral. No extension continuous in the ambient operator norm is required. -/
theorem densityIntegral_positive_map
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [SeparableSpace G]
    (L : HermitianTC H →L[ℝ] HermitianTC G)
    (hL : ∀ T, Positive T → Positive (L T))
    {f : X → HermitianTC H} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    densityIntegral (fun x => L (f x)) μ = L (densityIntegral f μ) := by
  rw [densityIntegral_eq_bochner (L.integrable_comp hf) (hp.mono fun x hx => hL _ hx),
    densityIntegral_eq_bochner hf hp]
  exact L.integral_comp_comm hf

end CVQKD.SecondSimplification

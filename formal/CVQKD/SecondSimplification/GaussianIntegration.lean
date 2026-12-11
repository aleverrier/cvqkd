import CVQKD.SecondSimplification.TraceNormIntegration
import CVQKD.Amplitude.ClippingFields

/-! The actual Gaussian marginals use ordinary trace-norm parameter
integration. This adopts the integral route, retaining the already established
aligned vector field and locally continuous CFC, rather than introducing a
second regularity framework based on normalized conditional vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification
  CVQKD.Resolution CVQKD.Operator CVQKD.Integration
  CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

/-- Even before imposing physical normalization, Fubini supplies the actual
Bob-density integrability. No separate scalar Gaussian normalization is needed. -/
theorem bobDensity_integrable_bochner (n : ℕ) (Λ : ParameterMatrix) :
    Integrable (bobDensity n Λ) volume := by
  apply densityIntegral_integrable_right
    (f := fun z : Outcome n × Outcome n => componentDensity n Set.univ Λ (z.2,z.1))
  · exact (componentDensity_integrable_records n MeasurableSet.univ Λ).swap
  · exact Eventually.of_forall fun z => componentDensity_positive n Set.univ Λ (z.2,z.1)

theorem bobConditional_measurable_bochner (n : ℕ) (Λ : ParameterMatrix) :
    AEStronglyMeasurable (bobConditional n Λ) volume := by
  have hp : Measurable (gaussianDensity n (bobVariance Λ)) :=
    (measurable_gaussianDensity n).comp (measurable_const.prodMk measurable_id)
  exact hp.inv.aestronglyMeasurable.smul (bobDensity_integrable_bochner n Λ).aestronglyMeasurable

/-- Reassociate the parameter/Alice/Bob product once, then integrate Alice
in the complete trace-norm space. The density is the literal existing field. -/
theorem bobDensity_integrable_joint_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun p : ParameterMatrix × Outcome n => bobDensity n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let ν := normalizedMeasure n η
  let := normalizedMeasure_probability n hn hη0 hη1
  have he := ((MeasurePreserving.id ν).prod
    (measurePreserving_swap (μ := (volume : Measure (Outcome n)))
      (ν := (volume : Measure (Outcome n))))).comp
      (measurePreserving_prodAssoc ν (volume : Measure (Outcome n)) volume)
  apply densityIntegral_integrable_right
    (f := fun p : (ParameterMatrix × Outcome n) × Outcome n =>
      componentDensity n Set.univ p.1.1 (p.2,p.1.2))
  · exact he.integrable_comp_of_integrable
      (componentDensity_integrable_joint n hn hη0 hη1 MeasurableSet.univ)
  · exact Eventually.of_forall fun p => componentDensity_positive n Set.univ p.1.1 (p.2,p.1.2)

theorem bobConditional_measurable_joint_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobConditional n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  have hm := (bobDensity_integrable_joint_bochner n hn hη0 hη1).aestronglyMeasurable
  have hp : Measurable (fun p : ParameterMatrix × Outcome n => gaussianDensity n (bobVariance p.1) p.2) :=
    (measurable_gaussianDensity n).comp ((actual_covariance_measurable.2.1.comp measurable_fst).prodMk measurable_snd)
  exact hp.inv.aestronglyMeasurable.smul hm

theorem eveMarginal_measurable_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (eveMarginal n) (normalizedMeasure n η) := by
  apply densityIntegral_measurable_right
    (bobDensity_integrable_joint_bochner n hn hη0 hη1).aestronglyMeasurable
  · exact Eventually.of_forall (bobDensity_integrable_bochner n)
  · exact (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
      Eventually.of_forall (bobDensity_positive n (by omega) Λ hΛ)

/-- The original lower threshold is measurable by its own two-factor formula;
this does not pull in the older padded conditional threshold as a pair field. -/
theorem lowerThreshold_measurable (n : ℕ) (t : ℝ) :
    Measurable (fun Λ => actualLowerThreshold n Λ t) := by
  have h1 := actual_ratios_measurable.1
  have h2 := actual_ratios_measurable.2.1
  have hS : Measurable (fun Λ => ∑ j, thermalEntropy (actualThermalRatios Λ j)) := by
    simp only [Fin.sum_univ_two, actualThermalRatios, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (measurable_thermalEntropy.comp h1).add (measurable_thermalEntropy.comp h2)
  unfold actualLowerThreshold
  fun_prop

theorem lowerAmplitudeFilter_measurable_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    AEStronglyMeasurable (lowerAmplitudeFilter n t) (normalizedMeasure n η) :=
  clipping_F_measurable (lowerThreshold_measurable n t).aestronglyMeasurable
    (eveMarginal_measurable_bochner n hn hη0 hη1)
    (Eventually.of_forall fun _ => Real.exp_pos _)
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_positive n (by omega) Λ hΛ)
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_trace n (by omega) Λ hΛ)

theorem conditionalFilter_measurable_bochner (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {β : ℝ} (hβ : 0 < β) :
    AEStronglyMeasurable (fun y => upperClipFilter β (bobConditional n Λ y)) volume :=
  clipping_G_measurable aestronglyMeasurable_const (bobConditional_measurable_bochner n Λ)
    (Eventually.of_forall fun _ => hβ)
    (Eventually.of_forall (bobConditional_positive n hn Λ hΛ))
    (Eventually.of_forall (bobConditional_trace n hn Λ hΛ))

theorem conditionalFilter_measurable_joint_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {β : ParameterMatrix → ℝ}
    (hb : AEStronglyMeasurable β (normalizedMeasure n η))
    (hb0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < β Λ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n =>
      upperClipFilter (β p.1) (bobConditional n p.1 p.2))
      ((normalizedMeasure n η).prod volume) := by
  have hΛ : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n hη1)
  exact clipping_G_measurable hb.comp_fst
    (bobConditional_measurable_joint_bochner n hn hη0 hη1)
    (quasiMeasurePreserving_fst.ae hb0)
    (hΛ.mono fun p hp => bobConditional_positive n (by omega) p.1 hp p.2)
    (hΛ.mono fun p hp => bobConditional_trace n (by omega) p.1 hp p.2)

end CVQKD.SecondSimplification

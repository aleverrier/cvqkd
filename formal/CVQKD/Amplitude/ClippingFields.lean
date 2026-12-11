import CVQKD.Amplitude.OpticalFields
import CVQKD.Integration.ComponentCertificate

/-! Actual aligned vector fields for the unchanged Gaussian filters and
confidence region. Density identities are pointwise even at default parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

section General
variable {X H G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem aestronglyMeasurable_apply {A : X → H →L[ℂ] G} {v : X → H}
    (hA : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => A x (v x)) μ :=
  (show Continuous (fun p : (H →L[ℂ] G) × H => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hv)

theorem memLp_apply_contraction {A : X → H →L[ℂ] G} {v : X → H}
    (hA : AEStronglyMeasurable A μ) (hv : MemLp v 2 μ)
    (hn : ∀ᵐ x ∂μ, ‖A x‖ ≤ 1) : MemLp (fun x => A x (v x)) 2 μ := by
  apply hv.of_le (aestronglyMeasurable_apply hA hv.1)
  filter_upwards [hn] with x hx
  exact ((A x).le_opNorm (v x)).trans
    ((mul_le_mul_of_nonneg_right hx (norm_nonneg (v x))).trans_eq (one_mul _))

variable [CompleteSpace H]

@[simp] theorem rankOne_zero : rankOneHermitian (0 : H) = 0 := by
  apply norm_eq_zero.mp
  simp only [rankOneHermitian_norm, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

omit [MeasurableSpace X] in
theorem rankOne_indicator (A : Set X) (v : X → H) (x : X) :
    rankOneHermitian (A.indicator v x) = A.indicator (fun x => rankOneHermitian (v x)) x := by
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
  · simp only [Set.indicator_of_notMem hx, rankOne_zero]

end General

def lowerAmplitudeFilter (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) :
    CanonicalCopy n →L[ℂ] CanonicalCopy n :=
  lowerClipFilter (actualLowerThreshold n Λ t) (eveMarginal n Λ)

def upperAmplitudeFilter (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (y : Outcome n) :
    CanonicalCopy n →L[ℂ] CanonicalCopy n :=
  upperClipFilter (actualUpperThreshold n Λ t) (bobConditional n Λ y)

def filteredComponentAmplitude (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (z : Records n) :
    CanonicalCopy n :=
  lowerAmplitudeFilter n t Λ (upperAmplitudeFilter n t Λ z.2 (componentAmplitude n Set.univ Λ z))

def clippedComponentAmplitude (n : ℕ) (t u : ℝ) (lo hi : Fin 4 → ℝ)
    (Λ : ParameterMatrix) (z : Records n) : CanonicalCopy n :=
  if componentParameters Λ ∈ confidenceSet n u lo hi then
    if clippingAdmissible Λ (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t) then
      (gramAcceptance n lo hi).indicator (filteredComponentAmplitude n t Λ) z
    else 0
  else 0

theorem firstAmplitude_density (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (z : Records n) :
    rankOneHermitian (upperAmplitudeFilter n t Λ z.2 (componentAmplitude n Set.univ Λ z)) =
      firstWitness n Λ (upperAmplitudeFilter n t Λ) z := by
  rw [firstWitness, ← componentAmplitude_density, sandwichMap_rankOneHermitian]

theorem filteredComponentAmplitude_density (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (z : Records n) :
    rankOneHermitian (filteredComponentAmplitude n t Λ z) =
      fullWitness n Λ (lowerAmplitudeFilter n t Λ) (upperAmplitudeFilter n t Λ) z := by
  rw [fullWitness, ← firstAmplitude_density, sandwichMap_rankOneHermitian]
  rfl

theorem clippedComponentAmplitude_density (n : ℕ) (t u : ℝ) (lo hi : Fin 4 → ℝ)
    (Λ : ParameterMatrix) (z : Records n) :
    rankOneHermitian (clippedComponentAmplitude n t u lo hi Λ z) =
      confidenceSelectedWitness n t u lo hi Λ z := by
  unfold clippedComponentAmplitude confidenceSelectedWitness totalClippingWitness
  split_ifs
  · rw [rankOne_indicator]
    simp only [continuousClippingWitness, acceptedWitness, filteredComponentAmplitude_density]
    rfl
  · exact rankOne_zero
  · exact rankOne_zero

theorem lowerAmplitudeFilter_measurable (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    AEStronglyMeasurable (lowerAmplitudeFilter n t) (normalizedMeasure n η) :=
  actualClipping_F_measurable_joint n hn hη0 hη1
    (actual_thresholds_measurable n t).1.aestronglyMeasurable
    (Eventually.of_forall (fun _ => Real.exp_pos _))

theorem upperAmplitudeFilter_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => upperAmplitudeFilter n t p.1 p.2)
      ((normalizedMeasure n η).prod volume) :=
  actualClipping_G_measurable_joint n hn hη0 hη1
    (actual_thresholds_measurable n t).2.aestronglyMeasurable
    (Eventually.of_forall (fun _ => Real.exp_pos _))

theorem filteredComponentAmplitude_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Records n => filteredComponentAmplitude n t p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact aestronglyMeasurable_apply (lowerAmplitudeFilter_measurable n hn hη0 hη1 t).comp_fst
    (aestronglyMeasurable_apply
      (bobField_lift_measurable (upperAmplitudeFilter_measurable_joint n hn hη0 hη1 t))
      (componentAmplitude_measurable_joint n hn hη1 MeasurableSet.univ))

theorem clippedComponentAmplitude_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t u : ℝ) (lo hi : Fin 4 → ℝ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Records n => clippedComponentAmplitude n t u lo hi p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hm := (filteredComponentAmplitude_measurable_joint n hn hη0 hη1 t).indicator
    ((measurableSet_gramAcceptance n lo hi).preimage measurable_snd)
  have hv : MeasurableSet {p : ParameterMatrix × Records n |
      clippingAdmissible p.1 (actualLowerThreshold n p.1 t) (actualUpperThreshold n p.1 t)} :=
    (clippingAdmissible_measurable (actual_thresholds_measurable n t).1
    (actual_thresholds_measurable n t).2).preimage measurable_fst
  have hc : MeasurableSet {p : ParameterMatrix × Records n |
      componentParameters p.1 ∈ confidenceSet n u lo hi} :=
    (measurableSet_component_mem_confidence n u lo hi).preimage measurable_fst
  exact (hm.indicator hv).indicator hc

theorem clippedComponentAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t u : ℝ) (lo hi : Fin 4 → ℝ) :
    MemLp (fun p : ParameterMatrix × Records n => clippedComponentAmplitude n t u lo hi p.1 p.2) 2
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (clippedComponentAmplitude_measurable_joint n hn hη0 hη1 t u lo hi)).mpr
  have hwi := (totalClippingWitness_integrable_joint n hn hη0 hη1
    (measurableSet_gramAcceptance n lo hi) (actual_thresholds_measurable n t).1
    (actual_thresholds_measurable n t).2).indicator
    ((measurableSet_component_mem_confidence n u lo hi).preimage measurable_fst)
  have hit := traceCLM.integrable_comp hwi
  change Integrable (fun p : ParameterMatrix × Records n =>
    realTrace (confidenceSelectedWitness n t u lo hi p.1 p.2)) _ at hit
  simpa only [← clippedComponentAmplitude_density, rankOneHermitian_trace] using hit

end CVQKD.Amplitude

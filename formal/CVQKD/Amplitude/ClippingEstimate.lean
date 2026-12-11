import CVQKD.Amplitude.ClippingFields

/-! The two actual spectral losses control squared amplitude error directly.
The filters are used in their prescribed order, without commutativity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

section General
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] {μ : Measure X}

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem norm_sub_sq_two_step (v u w : H) :
    ‖v - w‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u - w‖ ^ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub v u w
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖v-u‖ - ‖u-w‖)]

theorem sequential_vector_defect (F G : H →L[ℂ] H)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (v : H) :
    ‖v - F (G v)‖ ^ 2 ≤
      2 * (‖v‖ ^ 2 - ‖G v‖ ^ 2) + 2 * (‖G v‖ ^ 2 - ‖F (G v)‖ ^ 2) := by
  have h := norm_sub_sq_two_step v (G v) (F (G v))
  have hG := positiveContraction_vector_defect G hG0 hG1 v
  have hF := positiveContraction_vector_defect F hF0 hF1 (G v)
  linarith

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem indicator_sq_error_integral_le {A : Set X} (hA : MeasurableSet A)
    {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ x, ‖A.indicator v x - A.indicator w x‖ ^ 2 ∂μ) ≤
      ∫ x, ‖v x - w x‖ ^ 2 ∂μ := by
  apply integral_mono
    ((memLp_two_iff_integrable_sq_norm ((hv.indicator hA).sub (hw.indicator hA)).1).mp
      ((hv.indicator hA).sub (hw.indicator hA)))
    ((memLp_two_iff_integrable_sq_norm (hv.sub hw).1).mp (hv.sub hw))
  intro x
  simp only [Pi.sub_apply]
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, le_refl]
  · simp only [Set.indicator_of_notMem hx, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

end General

theorem fullAmplitude_error (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n} {εE εc : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG : AEStronglyMeasurable G volume)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hGc : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      operator (bobConditional n Λ y))
    (hE : filterLoss F (eveMarginal n Λ) ≤ εE)
    (hc : (∫ y, gaussianDensity n (bobVariance Λ) y *
      filterLoss (G y) (bobConditional n Λ y)) ≤ εc) :
    MemLp (fun z : Records n => F (G z.2 (componentAmplitude n Set.univ Λ z))) 2 (recordMeasure n) ∧
    (∫ z, ‖componentAmplitude n Set.univ Λ z -
      F (G z.2 (componentAmplitude n Set.univ Λ z))‖ ^ 2 ∂recordMeasure n) ≤ 2 * εc + 2 * εE := by
  have hGn : ∀ y, ‖G y‖ ≤ 1 := fun y => positiveContraction_norm_le (G y) (hG0 y) (hG1 y)
  have hv : MemLp (componentAmplitude n Set.univ Λ) 2 (recordMeasure n) :=
    acceptedAmplitude_memLp n MeasurableSet.univ _
  have hvG := memLp_apply_contraction hG.comp_snd hv (Eventually.of_forall (fun z => hGn z.2))
  have hvF := memLp_apply_contraction (aestronglyMeasurable_const (b := F)) hvG
    (Eventually.of_forall (fun _ => positiveContraction_norm_le F hF0 hF1))
  have hc' : (∫ z, filterLoss (G z.2) (componentDensity n Set.univ Λ z) ∂recordMeasure n) ≤ εc := by
    rw [firstLoss_integral n hn Λ hΛ hG hGn]
    exact hc
  have he' : (∫ z, filterLoss F (firstWitness n Λ G z) ∂recordMeasure n) ≤ εE := by
    rw [secondLoss_integral n hn Λ hΛ F hG hGn]
    exact (filterLoss_mono F hF0 hF1 (theta_positive n hn Λ hΛ hG hGn)
      (eveMarginal_positive n hn Λ hΛ) (theta_le_marginal n hn Λ hΛ hG hGn hGc)).trans hE
  have hiG := filterLoss_integrable (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (firstWitness_integrable n Λ hG hGn)
  have hiF := filterLoss_integrable (firstWitness_integrable n Λ hG hGn)
    (fullWitness_integrable n Λ F hG hGn)
  refine ⟨hvF, ?_⟩
  calc
    _ ≤ ∫ z, (2 * filterLoss (G z.2) (componentDensity n Set.univ Λ z) +
        2 * filterLoss F (firstWitness n Λ G z)) ∂recordMeasure n := by
      apply integral_mono ((memLp_two_iff_integrable_sq_norm (hv.sub hvF).1).mp (hv.sub hvF))
        ((hiG.const_mul 2).add (hiF.const_mul 2))
      intro z
      have h := sequential_vector_defect F (G z.2) hF0 hF1 (hG0 z.2) (hG1 z.2)
        (componentAmplitude n Set.univ Λ z)
      simpa only [filterLoss, firstWitness, ← componentAmplitude_density, Pi.add_apply, Pi.sub_apply,
        sandwichMap_rankOneHermitian, rankOneHermitian_trace] using h
    _ = 2 * (∫ z, filterLoss (G z.2) (componentDensity n Set.univ Λ z) ∂recordMeasure n) +
        2 * (∫ z, filterLoss F (firstWitness n Λ G z) ∂recordMeasure n) := by
      rw [integral_add (hiG.const_mul 2) (hiF.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

theorem actualFilteredAmplitude_error (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {t : ℝ} (ht : 0 < t) :
    MemLp (filteredComponentAmplitude n t Λ) 2 (recordMeasure n) ∧
    (∫ z, ‖componentAmplitude n Set.univ Λ z - filteredComponentAmplitude n t Λ z‖ ^ 2
      ∂recordMeasure n) ≤ 4 * Real.exp (-t) := by
  have hF := clipping_F_contraction (actualLowerThreshold n Λ t) (operator (eveMarginal n Λ))
  have hG := fun y => clipping_G_contraction (show 0 < actualUpperThreshold n Λ t from Real.exp_pos _)
    (operator (bobConditional n Λ y))
  have h := fullAmplitude_error n hn Λ hΛ (lowerAmplitudeFilter n t Λ) hF.1 hF.2
    (actualClipping_G_measurable n hn Λ hΛ (show 0 < actualUpperThreshold n Λ t from Real.exp_pos _))
    (fun y => (hG y).1) (fun y => (hG y).2)
    (fun y => (clipping_G_caps (show 0 < actualUpperThreshold n Λ t from Real.exp_pos _)
      (bobConditional_positive n hn Λ hΛ y)).1)
    (actual_eve_lower_filterLoss_le n hn Λ hΛ ht)
    (actual_weighted_conditional_loss_le n hn Λ hΛ ht)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

def amplitudeError (t u : ℝ) : ℝ := 4 * Real.exp (-t) + 12 * Real.exp (-u)

theorem actualClippedAmplitude_error (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (lo hi : Fin 4 → ℝ) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentAmplitude n (gramAcceptance n lo hi) Λ z -
        clippedComponentAmplitude n t u lo hi Λ z‖ ^ 2 ∂recordMeasure n) ≤ amplitudeError t u := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  by_cases hconf : componentParameters Λ ∈ confidenceSet n u lo hi
  · have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (actualUpperThreshold n Λ t) :=
      ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
    obtain ⟨hw, he⟩ := actualFilteredAmplitude_error n (by omega) Λ hΛ ht
    have hv₀ := acceptedAmplitude_memLp n MeasurableSet.univ (componentVector n Λ)
    have h := indicator_sq_error_integral_le (measurableSet_gramAcceptance n lo hi) hv₀ hw
    have heq : componentAmplitude n (gramAcceptance n lo hi) Λ =
        (gramAcceptance n lo hi).indicator (componentAmplitude n Set.univ Λ) := by
      simp only [componentAmplitude, acceptedAmplitude, Set.indicator_univ]
    simp only [clippedComponentAmplitude, if_pos hconf, if_pos hv, heq]
    exact (h.trans he).trans (le_add_of_nonneg_right (by positivity))
  · have he := actual_accepted_component_trace_bound n hu hun lo hi Λ hΛ hconf
    simp only [clippedComponentAmplitude, if_neg hconf, sub_zero]
    have heq (z : Records n) : ‖componentAmplitude n (gramAcceptance n lo hi) Λ z‖ ^ 2 =
        realTrace (componentDensity n (gramAcceptance n lo hi) Λ z) := by
      rw [← componentAmplitude_density, rankOneHermitian_trace]
    simp only [heq]
    exact he.trans (le_add_of_nonneg_left (by positivity))

end CVQKD.Amplitude

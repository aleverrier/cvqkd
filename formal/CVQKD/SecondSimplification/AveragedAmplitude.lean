import CVQKD.SecondSimplification.TracePairing
import CVQKD.Amplitude.ClippingEstimate

/-! The commuting-state trace estimate after integrating the literal Alice
field, and its full-record Gaussian consumer. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification
  CVQKD.Resolution CVQKD.Operator CVQKD.Integration
  CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

/-- Actual phase-aligned fibre identity, justified by the existing positive
density integral and bounded sandwich transport. -/
theorem actual_amplitude_fiber_error_eq (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F G : CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    (∫ x, ‖componentAmplitude n Set.univ Λ (x,y) -
      F (G (componentAmplitude n Set.univ Λ (x,y)))‖ ^ 2) =
      realTrace (sandwichMap (1 - F * G) (bobDensity n Λ y)) := by
  have hi := componentDensity_bobFiber_integrable n hn Λ hΛ y
  have hp : ∀ᵐ x ∂(volume : Measure (Outcome n)),
      Positive (componentDensity n Set.univ Λ (x,y)) :=
    Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y)
  have hs : Integrable (fun x => sandwichMap (1 - F * G)
      (componentDensity n Set.univ Λ (x,y))) volume :=
    (sandwichCLM (1 - F * G)).integrable_comp hi
  have heq (x : Outcome n) : ‖componentAmplitude n Set.univ Λ (x,y) -
      F (G (componentAmplitude n Set.univ Λ (x,y)))‖ ^ 2 =
      realTrace (sandwichMap (1 - F * G) (componentDensity n Set.univ Λ (x,y))) := by
    rw [← componentAmplitude_density, sandwichMap_rankOneHermitian, rankOneHermitian_trace]
    rfl
  simp_rw [heq]
  rw [← densityIntegral_trace hs (hp.mono fun _ hx => sandwichMap_positive _ hx),
    ← sandwich_densityIntegral (1 - F * G) hi hp]
  rfl

/-- The normalized conditional-state version, including the true Gaussian
Bob weight.  There is no normalization by acceptance probability. -/
theorem actual_amplitude_fiber_error_le (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F G : CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hGR : Commute G (operator (bobConditional n Λ y))) :
    (∫ x, ‖componentAmplitude n Set.univ Λ (x,y) -
      F (G (componentAmplitude n Set.univ Λ (x,y)))‖ ^ 2) ≤
      gaussianDensity n (bobVariance Λ) y *
        (1 - realTrace (sandwichMap (F * G) (bobConditional n Λ y))) := by
  rw [actual_amplitude_fiber_error_eq n hn Λ hΛ F G y,
    bobDensity_eq_density_smul_conditional n hn Λ hΛ y, map_smul, map_smul, smul_eq_mul]
  have h := commuting_sequential_trace_defect F G hF0 hF1 hG0 hG1
    (bobConditional_positive n hn Λ hΛ y) hGR
  rw [bobConditional_trace n hn Λ hΛ y] at h
  exact mul_le_mul_of_nonneg_left h (gaussianDensity_nonneg n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)

/-- Integrating Alice first is essential: the two losses have coefficient
one only under commutation of G with the actual Bob-conditional state. -/
theorem actual_full_amplitude_loss_sum (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG : AEStronglyMeasurable G volume)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hGR : ∀ y, Commute (G y) (operator (bobConditional n Λ y))) :
    MemLp (fun z : Records n => F (G z.2 (componentAmplitude n Set.univ Λ z))) 2 (recordMeasure n) ∧
    (∫ z, ‖componentAmplitude n Set.univ Λ z -
      F (G z.2 (componentAmplitude n Set.univ Λ z))‖ ^ 2 ∂recordMeasure n) ≤
      (∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss (G y) (bobConditional n Λ y)) +
        filterLoss F (theta n Λ G) := by
  have hGn : ∀ y, ‖G y‖ ≤ 1 := fun y => positiveContraction_norm_le (G y) (hG0 y) (hG1 y)
  have hv : MemLp (componentAmplitude n Set.univ Λ) 2 (recordMeasure n) :=
    acceptedAmplitude_memLp n MeasurableSet.univ _
  have hvG := memLp_apply_contraction hG.comp_snd hv (Eventually.of_forall (fun z => hGn z.2))
  have hvF := memLp_apply_contraction (aestronglyMeasurable_const (b := F)) hvG
    (Eventually.of_forall (fun _ => positiveContraction_norm_le F hF0 hF1))
  have hiG := filterLoss_integrable (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (firstWitness_integrable n Λ hG hGn)
  have hiF := filterLoss_integrable (firstWitness_integrable n Λ hG hGn)
    (fullWitness_integrable n Λ F hG hGn)
  have hiE : Integrable (fun z : Records n => ‖componentAmplitude n Set.univ Λ z -
      F (G z.2 (componentAmplitude n Set.univ Λ z))‖ ^ 2) (recordMeasure n) :=
    (memLp_two_iff_integrable_sq_norm (hv.sub hvF).1).mp (hv.sub hvF)
  have hsum : Integrable (fun z : Records n =>
      filterLoss (G z.2) (componentDensity n Set.univ Λ z) +
      filterLoss F (firstWitness n Λ G z)) (recordMeasure n) := hiG.add hiF
  refine ⟨hvF, ?_⟩
  calc
    _ = ∫ y, ∫ x, ‖componentAmplitude n Set.univ Λ (x,y) -
        F (G y (componentAmplitude n Set.univ Λ (x,y)))‖ ^ 2 :=
      integral_prod_symm _ hiE
    _ ≤ ∫ y, ∫ x, (filterLoss (G y) (componentDensity n Set.univ Λ (x,y)) +
        filterLoss F (firstWitness n Λ G (x,y))) := by
      apply integral_mono hiE.integral_prod_right hsum.integral_prod_right
      intro y
      dsimp only
      have hi₀ := componentDensity_bobFiber_integrable n hn Λ hΛ y
      have hi₁ := firstWitness_fiber_integrable n hn Λ hΛ G y
      have hi₂ := fullWitness_fiber_integrable n hn Λ hΛ F G y
      rw [integral_add (filterLoss_integrable hi₀ hi₁) (filterLoss_integrable hi₁ hi₂),
        ← filterLoss_densityIntegral (G y) hi₀ (Eventually.of_forall fun x =>
          componentDensity_positive n Set.univ Λ (x,y)),
        ← filterLoss_densityIntegral F hi₁ (Eventually.of_forall fun x =>
          firstWitness_positive n Λ G (x,y)), firstWitness_bobIntegral n hn Λ hΛ G y]
      change _ ≤ filterLoss (G y) (bobDensity n Λ y) +
        filterLoss F (sandwichMap (G y) (bobDensity n Λ y))
      rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y,
        map_smul, filterLoss_smul, filterLoss_smul]
      have h := actual_amplitude_fiber_error_le n hn Λ hΛ F (G y) y hF0 hF1
        (hG0 y) (hG1 y) (hGR y)
      apply h.trans_eq
      simp only [filterLoss, bobConditional_trace n hn Λ hΛ y, sandwichMap_comp, ← mul_def]
      ring
    _ = (∫ z, filterLoss (G z.2) (componentDensity n Set.univ Λ z) ∂recordMeasure n) +
        (∫ z, filterLoss F (firstWitness n Λ G z) ∂recordMeasure n) := by
      rw [← integral_prod_symm _ hsum]
      exact integral_add hiG hiF
    _ = _ := by rw [firstLoss_integral n hn Λ hΛ hG hGn, secondLoss_integral n hn Λ hΛ F hG hGn]

/-- The actual weighted conditional loss is exactly the missing trace of
Theta.  Both scalar integrands are integrable before subtraction. -/
theorem theta_mass_defect (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    1 - realTrace (theta n Λ G) =
      ∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss (G y) (bobConditional n Λ y) := by
  have hs : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hi := firstMarginal_integrable n hn Λ hΛ hG hGn
  have hit : Integrable (fun y => realTrace (sandwichMap (G y) (bobDensity n Λ y))) volume :=
    traceCLM.integrable_comp hi
  have hθ : realTrace (theta n Λ G) =
      ∫ y, realTrace (sandwichMap (G y) (bobDensity n Λ y)) :=
    densityIntegral_trace hi (Eventually.of_forall fun y =>
      sandwichMap_positive _ (bobDensity_positive n hn Λ hΛ y))
  rw [hθ, ← integral_gaussianDensity n hs,
    ← integral_sub (integrable_gaussianDensity n hs) hit]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y,
    map_smul, map_smul, smul_eq_mul, filterLoss, bobConditional_trace n hn Λ hΛ y]
  ring

/-- The sharp intermediate averaged estimate is exactly one minus the
filtered output mass, not a pointwise rank-one assertion. -/
theorem actual_full_amplitude_error_mass (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG : AEStronglyMeasurable G volume)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hGR : ∀ y, Commute (G y) (operator (bobConditional n Λ y))) :
    MemLp (fun z : Records n => F (G z.2 (componentAmplitude n Set.univ Λ z))) 2 (recordMeasure n) ∧
    (∫ z, ‖componentAmplitude n Set.univ Λ z -
      F (G z.2 (componentAmplitude n Set.univ Λ z))‖ ^ 2 ∂recordMeasure n) ≤
        1 - realTrace (sandwichMap F (theta n Λ G)) := by
  have h := actual_full_amplitude_loss_sum n hn Λ hΛ F hF0 hF1 hG hG0 hG1 hGR
  have hGn : ∀ y, ‖G y‖ ≤ 1 := fun y => positiveContraction_norm_le (G y) (hG0 y) (hG1 y)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [← theta_mass_defect n hn Λ hΛ hG hGn]
  unfold filterLoss
  ring

/-- Loss monotonicity against the actual Eve marginal yields one copy of
each spectral error after the sharp averaged estimate. -/
theorem actual_full_amplitude_error (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n} {εE εc : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG : AEStronglyMeasurable G volume)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hGR : ∀ y, Commute (G y) (operator (bobConditional n Λ y)))
    (hGc : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      operator (bobConditional n Λ y))
    (hE : filterLoss F (eveMarginal n Λ) ≤ εE)
    (hc : (∫ y, gaussianDensity n (bobVariance Λ) y *
      filterLoss (G y) (bobConditional n Λ y)) ≤ εc) :
    MemLp (fun z : Records n => F (G z.2 (componentAmplitude n Set.univ Λ z))) 2 (recordMeasure n) ∧
    (∫ z, ‖componentAmplitude n Set.univ Λ z -
      F (G z.2 (componentAmplitude n Set.univ Λ z))‖ ^ 2 ∂recordMeasure n) ≤ εc + εE := by
  have h := actual_full_amplitude_error_mass n hn Λ hΛ F hF0 hF1 hG hG0 hG1 hGR
  have hGn : ∀ y, ‖G y‖ ≤ 1 := fun y => positiveContraction_norm_le (G y) (hG0 y) (hG1 y)
  have hE' := (filterLoss_mono F hF0 hF1 (theta_positive n hn Λ hΛ hG hGn)
    (eveMarginal_positive n hn Λ hΛ) (theta_le_marginal n hn Λ hΛ hG hGn hGc)).trans hE
  have heq : 1 - realTrace (sandwichMap F (theta n Λ G)) =
      (1 - realTrace (theta n Λ G)) + filterLoss F (theta n Λ G) := by
    unfold filterLoss
    ring
  refine ⟨h.1, h.2.trans ?_⟩
  rw [heq, theta_mass_defect n hn Λ hΛ hG hGn]
  exact _root_.add_le_add hc hE'

end CVQKD.SecondSimplification

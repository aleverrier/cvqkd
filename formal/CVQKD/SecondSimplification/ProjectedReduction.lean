import CVQKD.SecondSimplification.ProjectedWitness
import CVQKD.Amplitude.ReductionSharp

/-! The complete recovered full-record resource with a subnormalised
auxiliary reference. Gaussian integrability and finite leakage follow from the
proved component mass cap; redundant normalization fields are not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude CVQKD.Energy
  CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

/-- The full continuous witness and its actual subnormalised reference. All
fields are constructed below before this proposition is supplied downstream. -/
def SubnormalResourceConclusion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (n K : ℕ) (η b d : ℝ) (A : Set (Records n)) (s : ParameterMatrix → ℝ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) : Prop :=
  ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
    Integrable W (recordMeasure n) ∧
    (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
    (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
    Integrable (fun z => ‖acceptedDensity n A ρ z - W z‖) (recordMeasure n) ∧
    (∫ z, ‖acceptedDensity n A ρ z - W z‖ ∂recordMeasure n) ≤ d ∧
    AEStronglyMeasurable σ (normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, Positive (σ Λ) ∧ realTrace (σ Λ) ≤ 1) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => W (x,y)) volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator (mixedReference n η s σ y))

/-- Projection, exact finite recovery, controlled inversion of both records,
and positive flag discard produce the actual full-record resource. -/
theorem cutoffProjectedReduction
    (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n K η b (2 * Real.sqrt (deFinettiCoefficient n K η * ε))
      A cert.width (ofPositive ρ hρ) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  obtain ⟨e0, he0⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
  let Φ := physicalRecoveryCLM n K ρ hρ hs e0 he0
  let U := (fixedEnsemble n K).unitary
  let σ := projectedReference n K cert
  let Ψ := discardedMap Φ
  obtain ⟨W, hi, hp, hm, he, hd⟩ := projectedAmplitudeWitness n hn K hη0 hη1 herr hA cert ρ hρ hs ht
  obtain ⟨hΦ, hΦt, hΦc⟩ := physicalRecovery_transport_capabilities n K ρ hρ hs e0 he0
  have hΨ : ∀ T, Positive T → Positive (Ψ T) := fun _ h => discardedMap_positive Φ hΦ h
  have hΨt : ∀ T, Positive T → realTrace (Ψ T) = realTrace T := fun _ h => discardedMap_trace Φ hΦt h
  have hσ := projectedReference_measurable n K cert
  have hσn := projectedReference_subnormal n K cert
  have hσp := hσn.mono (fun _ h => h.1)
  have hσt := hσn.mono (fun _ h => h.2)
  have hci := controlledImage_integrable n U Φ hi
  have hcp := controlledImage_positive n U Φ hΦ hp
  have hcm : (∫ z, realTrace (controlledImage n U Φ W z) ∂recordMeasure n) ≤ 1 := by
    change (∫ z, realTrace (controlledImage n U Φ W z) ∂volume.prod volume) ≤ 1
    rw [controlledImage_trace_integral n U Φ hΦt hi hp]
    exact hm
  have hinv (j : Flag n K) (z : Records n) :
      z ∈ A ↔ (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A := by
    simpa only [MeasurableEquiv.apply_symm_apply] using hAi ((fixedEnsemble n K).unitary j)
      ((recordAction n ((fixedEnsemble n K).unitary j)).symm z)
  have hactual (z : Records n) : controlledImage n U Φ
      (projectedCanonicalDensity n K A (ofPositive ρ hρ)) z = acceptedDensity n A (ofPositive ρ hρ) z :=
    controlledImage_projectedCanonical n K ρ hρ hs e0 he0 A hinv z
  have herror := (controlledImage_error_integral_le n U Φ hΦ hΦt hΦc
    (projectedCanonicalDensity_integrable n K hA _) hi).trans he
  have hj := gaussianEveJoint_integrable_subnormal n cert.width_measurable cert.width_positive hσ hσp hσt
  have hjp := gaussianEveJoint_positive n cert.width_positive hσp
  have href : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      Ψ (finiteGaussianReference n cert.width σ (normalizedMeasure n η) y) =
        mixedReference n η cert.width (fun Λ => Ψ (σ Λ)) y := by
    filter_upwards [hj.prod_left_ae, ae_swap_fibers hjp] with y hiy hpy
    have ht := densityIntegral_positive_map Ψ hΨ hiy hpy
    rw [densityIntegral_eq_bochner hiy hpy] at ht
    simpa only [map_smul, finiteGaussianReference, mixedReference, σ] using ht.symm
  have hmargin := controlledImage_marginal_le n U Φ hΦ hΦc hi hp
    (finiteGaussianReference n cert.width σ (normalizedMeasure n η))
    (fun j y => finiteGaussianReference_invariant n cert.width σ (normalizedMeasure n η) (U j) y)
    (deFinettiCoefficient n K η * (2 : ℝ) ^ b) hd
  refine ⟨controlledImage n U Φ W, fun Λ => Ψ (σ Λ), hci, hcp, hcm,
    ((integrable_acceptedDensity n hA _).sub hci).norm, ?_,
    Ψ.continuous.comp_aestronglyMeasurable hσ, ?_, ?_⟩
  · simpa only [hactual, recordMeasure] using herror
  · filter_upwards [hσn] with Λ hΛ
    exact ⟨hΨ _ hΛ.1, (hΨt _ hΛ.1).trans_le hΛ.2⟩
  · filter_upwards [hmargin, href] with y hy hry
    rwa [hry] at hy

theorem arbitraryProjectedReduction_sharp (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (R : ℝ) (hR : 0 < R) (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (ht : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n K η b (amplitudeResourceError n K η R ε) A cert.width (ofPositive ρ hρ) := by
  let T := ofPositive ρ hρ
  let TK := photonTruncate K T
  have hT : Positive T := hρ
  have hTK : Positive TK := photonTruncate_positive K hT
  have htK : realTrace TK ≤ 1 := (photonTruncate_trace_le K hT).trans ht
  have result := cutoffProjectedReduction n hn K η hη0 hη1 herr A hA hAi ε b cert
    (toTC TK) hTK (photonTruncate_supported K T) htK
  change SubnormalResourceConclusion n K η b (2 * Real.sqrt (deFinettiCoefficient n K η * ε))
    A cert.width TK at result
  obtain ⟨W, σPrime, hi, hp, hm, hei, he, hσm, hσn, hd⟩ := result
  have hiT := integrable_acceptedDensity n hA T
  have hiK := integrable_acceptedDensity n hA TK
  have hie := (hiT.sub hiK).norm
  have henergy := recordedTruncation_error_sharp n (by omega) K hR.le hA hB hT ht
  refine ⟨W, σPrime, hi, hp, hm, (hiT.sub hi).norm, ?_, hσm, hσn, hd⟩
  calc
    _ ≤ ∫ z, (‖acceptedDensity n A T z - acceptedDensity n A TK z‖ +
        ‖acceptedDensity n A TK z - W z‖) ∂recordMeasure n :=
      integral_mono (hiT.sub hi).norm (hie.add hei)
        (fun z => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A TK z‖ ∂recordMeasure n) +
        ∫ z, ‖acceptedDensity n A TK z - W z‖ ∂recordMeasure n := integral_add hie hei
    _ ≤ _ := add_le_add henergy he

end CVQKD.SecondSimplification

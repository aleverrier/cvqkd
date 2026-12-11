import CVQKD.SecondSimplification.ProjectedRecovery
import CVQKD.SecondSimplification.SubnormalReference

/-! The globally mass-corrected amplitude witness enters recovery through
actual canonical-copy projection. The reference loses exactly the projected
mass; it is never completed with a fallback or normalised by parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def projectedReference (n K : ℕ) {η ε b : ℝ} {A : Set (Records n)}
    (cert : AmplitudeCertificates n η A ε b) (Λ : ParameterMatrix) : HermitianTC (ABFinite n K) :=
  copyProjectionCLM n K (cert.reference Λ)

theorem projectedAmplitudeWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ W : Records n → HermitianTC (ABFinite n K),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
      (∫ z, ‖projectedCanonicalDensity n K A (ofPositive ρ hρ) z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * ε) ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)), operator (∫ x, W (x,y) ∂volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator
          (finiteGaussianReference n cert.width (projectedReference n K cert) (normalizedMeasure n η) y)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  let C := copyProjectionCLM n K
  obtain ⟨W, hi, hp, hm, _hsupport, hei, he, hd⟩ :=
    canonicalFullAmplitudeWitness n hn K hη0 hη1 herr hA cert ρ hρ hs ht
  have hCi : Integrable (fun z => C (W z)) (recordMeasure n) := C.integrable_comp hi
  have hCp : ∀ᵐ z ∂recordMeasure n, Positive (C (W z)) :=
    hp.mono (fun _ h => copyProjectionCLM_positive n K h)
  have hri := fullGaussianReference_joint_integrable n cert.width_measurable cert.width_positive
    cert.reference_measurable cert.reference_positive cert.reference_trace
  have hrp : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      Positive (gaussianDensity n (cert.width p.1) p.2 • cert.reference p.1) := by
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.width_positive,
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.reference_positive] with p hp hσ
    exact hσ.smul (gaussianDensity_nonneg n hp p.2)
  refine ⟨fun z => C (W z), hCi, hCp, ?_, ?_, ?_⟩
  · apply le_trans _ hm
    apply integral_mono_ae (traceCLM.integrable_comp hCi) (traceCLM.integrable_comp hi)
    exact hp.mono (fun z hz => copyProjectionCLM_trace_le n K hz)
  · have hreal := projectedCanonicalDensity_integrable n K hA (ofPositive ρ hρ)
    apply le_trans _ he
    apply integral_mono (hreal.sub hCi).norm hei
    intro z
    change ‖C (acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z) - C (W z)‖ ≤ _
    rw [← map_sub]
    exact copyProjectionCLM_norm_le n K _
  · filter_upwards [hi.prod_left_ae, ae_swap_fibers hp, hd,
      hri.prod_left_ae, ae_swap_fibers hrp] with y hiy hpy hdy hry hrpy
    have hCw : C (densityIntegral (fun x => W (x,y)) volume) = ∫ x, C (W (x,y)) ∂volume := by
      rw [densityIntegral_eq_bochner hiy hpy]
      exact (C.integral_comp_comm hiy).symm
    have hCr : C (mixedReference n η cert.width cert.reference y) =
        finiteGaussianReference n cert.width (projectedReference n K cert) (normalizedMeasure n η) y := by
      change C (densityIntegral (fun Λ => gaussianDensity n (cert.width Λ) y • cert.reference Λ)
        (normalizedMeasure n η)) = _
      rw [densityIntegral_eq_bochner hry hrpy, ← C.integral_comp_comm hry]
      simp only [map_smul, finiteGaussianReference, projectedReference, C]
    have ho := positiveMap_operator_mono C.toLinearMap
      (fun _ h => copyProjectionCLM_positive n K h)
      (show operator (densityIntegral (fun x => W (x,y)) volume) ≤
        operator ((deFinettiCoefficient n K η * (2 : ℝ) ^ b) • mixedReference n η cert.width cert.reference y) from
        by simpa only [map_smul] using hdy)
    change operator (C (densityIntegral (fun x => W (x,y)) volume)) ≤
      operator (C ((deFinettiCoefficient n K η * (2 : ℝ) ^ b) • mixedReference n η cert.width cert.reference y)) at ho
    simpa only [hCw, map_smul, hCr] using ho


theorem projectedReference_measurable (n K : ℕ) {η ε b : ℝ} {A : Set (Records n)}
    (cert : AmplitudeCertificates n η A ε b) :
    AEStronglyMeasurable (projectedReference n K cert) (normalizedMeasure n η) :=
  (copyProjectionCLM n K).continuous.comp_aestronglyMeasurable cert.reference_measurable

theorem projectedReference_subnormal (n K : ℕ) {η ε b : ℝ} {A : Set (Records n)}
    (cert : AmplitudeCertificates n η A ε b) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      Positive (projectedReference n K cert Λ) ∧ realTrace (projectedReference n K cert Λ) ≤ 1 := by
  filter_upwards [cert.reference_positive, cert.reference_trace] with Λ hp ht
  exact ⟨copyProjectionCLM_positive n K hp, (copyProjectionCLM_trace_le n K hp).trans ht.le⟩

/-- Both honest records are undone on the finite flag before its positive
blocks are summed. Only the true canonical field is recovered exactly. -/
theorem controlledImage_projectedCanonical (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    controlledImage n (fixedEnsemble n K).unitary (physicalRecoveryCLM n K ρ hρ hs e0 he0)
      (projectedCanonicalDensity n K A (ofPositive ρ hρ)) z =
        acceptedDensity n A (ofPositive ρ hρ) z := by
  have he : (fun z => physicalRecoveryCLM n K ρ hρ hs e0 he0
      (projectedCanonicalDensity n K A (ofPositive ρ hρ) z)) =
      acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs)) :=
    funext (projection_acceptedDensity_physicalRecovery n K ρ hρ hs e0 he0 A)
  unfold controlledImage
  rw [he]
  exact discard_undoClassicalFlag_physicalFlagged n K ρ hρ hs A hA z

end CVQKD.SecondSimplification

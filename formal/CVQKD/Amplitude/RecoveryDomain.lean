import CVQKD.Amplitude.CanonicalLifting
import CVQKD.VirtualSymmetry.ControlledTransportTheorem
import CVQKD.VirtualSymmetry.ControlledPhysicalTransport

/-! The full-copy witness enters recovery through the trace-preserving
photon compression with vacuum fallback. This channel extends the domain;
it contributes no smoothing error and acts exactly on the actual canonical
field, whose separate copy support is proved here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem canonicalAmplitude_copy_support (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    ∃ v : ABFinite n K, cutoffInclude (ABModes n) K v = canonicalAmplitude n K A ρ z := by
  by_cases hz : z ∈ A
  · simp only [canonicalAmplitude, acceptedAmplitude, Set.indicator_of_mem hz,
      heterodyneAmplitude, canonicalVector, eveBra_physicalEmbed_vec]
    let v := contractedVector (fun a : ABIndex n K => opticalCoherent (recordAmplitude n z.1 z.2) a.val)
      (canonicalMatrix (physicalTwirl n K (inputMarginal n K (toTC ρ))))
    refine ⟨(((Real.pi ^ n)⁻¹ : ℝ) : ℂ) • v, ?_⟩
    rw [map_smul]
    change (((Real.pi ^ n)⁻¹ : ℝ) : ℂ) • cutoffInclude (ABModes n) K v =
      ((Real.pi ^ n)⁻¹ : ℝ) • cutoffInclude (ABModes n) K v
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  · refine ⟨0, ?_⟩
    simp only [map_zero, canonicalAmplitude, acceptedAmplitude, Set.indicator_of_notMem hz]

/-- Re-including the compressed actual field returns it exactly. The vacuum
fallback therefore vanishes on this field, but remains present on witnesses. -/
theorem canonicalDensity_reinclude (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    sandwichMap (cutoffInclude (ABModes n) K).toContinuousLinearMap (canonicalDensity n K A ρ z) =
      acceptedDensity n A (canonicalInput n K ρ) z := by
  obtain ⟨v, hv⟩ := canonicalAmplitude_copy_support n K A ρ z
  rw [canonicalDensity, ← canonicalAmplitude_density, ← hv]
  have he : photonCompressionCLM (ABModes n) K (rankOneHermitian (cutoffInclude (ABModes n) K v)) =
      rankOneHermitian v := by
    apply operator_injective
    have h := photonCompression_include (ABModes n) K (rankOneTC v v)
    rw [crossMap_rankOne] at h
    exact congrArg (fun T => T.val) h
  rw [he, sandwichMap_rankOneHermitian]
  rfl

def amplitudeCompressedReference (n K : ℕ) {η ε b : ℝ} {A : Set (Records n)}
    (cert : AmplitudeCertificates n η A ε b) (Λ : ParameterMatrix) : HermitianTC (ABFinite n K) :=
  photonCompressionCLM (ABModes n) K (cert.reference Λ)

theorem compressedAmplitudeWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ W : Records n → HermitianTC (ABFinite n K),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
      (∫ z, ‖canonicalDensity n K A (ofPositive ρ hρ) z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * ε) ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)), operator (∫ x, W (x,y) ∂volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator
          (finiteGaussianReference n cert.width (amplitudeCompressedReference n K cert) (normalizedMeasure n η) y)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  let C := photonCompressionCLM (ABModes n) K
  obtain ⟨W, hi, hp, hm, _hsupport, hei, he, hd⟩ :=
    canonicalFullAmplitudeWitness n hn K hη0 hη1 herr hA cert ρ hρ hs ht
  have hCi : Integrable (fun z => C (W z)) (recordMeasure n) := C.integrable_comp hi
  have hCp : ∀ᵐ z ∂recordMeasure n, Positive (C (W z)) :=
    hp.mono (fun _ h => photonCompressionCLM_positive _ _ h)
  have hri := fullGaussianReference_joint_integrable n cert.width_measurable cert.width_positive
    cert.reference_measurable cert.reference_positive cert.reference_trace
  have hrp : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      Positive (gaussianDensity n (cert.width p.1) p.2 • cert.reference p.1) := by
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.width_positive,
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.reference_positive] with p hp hσ
    exact hσ.smul (gaussianDensity_nonneg n hp p.2)
  refine ⟨fun z => C (W z), hCi, hCp, ?_, ?_, ?_⟩
  · simpa only [C, photonCompressionCLM_trace] using hm
  · have hreal := canonicalDensity_integrable n K hA (ofPositive ρ hρ)
    apply le_trans _ he
    apply integral_mono (hreal.sub hCi).norm hei
    intro z
    exact photonCompressionCLM_norm_sub_le (ABModes n) K _ _
  · filter_upwards [hi.prod_left_ae, ae_swap_fibers hp, hd,
      hri.prod_left_ae, ae_swap_fibers hrp] with y hiy hpy hdy hry hrpy
    have hCw : C (densityIntegral (fun x => W (x,y)) volume) = ∫ x, C (W (x,y)) ∂volume := by
      change photonCompressionCLM (ABModes n) K (densityIntegral (fun x => W (x,y)) volume) = _
      rw [photonCompression_densityIntegral (ABModes n) K hiy hpy]
      exact finite_densityIntegral_eq_integral (C.integrable_comp hiy)
        (hpy.mono (fun _ h => photonCompressionCLM_positive _ _ h))
    have hCr : C (mixedReference n η cert.width cert.reference y) =
        finiteGaussianReference n cert.width (amplitudeCompressedReference n K cert) (normalizedMeasure n η) y := by
      change photonCompressionCLM (ABModes n) K
        (densityIntegral (fun Λ => gaussianDensity n (cert.width Λ) y • cert.reference Λ) (normalizedMeasure n η)) = _
      rw [photonCompression_densityIntegral (ABModes n) K hry hrpy]
      rw [finite_densityIntegral_eq_integral (C.integrable_comp hry)
        (hrpy.mono (fun _ h => photonCompressionCLM_positive _ _ h))]
      simp only [map_smul, finiteGaussianReference, amplitudeCompressedReference]
      rfl
    have ho := positiveMap_operator_mono C.toLinearMap
      (fun _ h => photonCompressionCLM_positive _ _ h)
      (show operator (densityIntegral (fun x => W (x,y)) volume) ≤
        operator ((deFinettiCoefficient n K η * (2 : ℝ) ^ b) • mixedReference n η cert.width cert.reference y) from
        by simpa only [map_smul] using hdy)
    change operator (C (densityIntegral (fun x => W (x,y)) volume)) ≤
      operator (C ((deFinettiCoefficient n K η * (2 : ℝ) ^ b) • mixedReference n η cert.width cert.reference y)) at ho
    simpa only [hCw, map_smul, hCr] using ho

/-- Recovery, inverse rotation of both honest records, and flag discard
transport the coherent witness with the same coefficient and reference law. -/
theorem cutoffAmplitudeReduction [SeparableSpace E] [Nontrivial E]
    (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    CutoffReductionConclusion n K η ε b A cert.width (ofPositive ρ hρ) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  obtain ⟨e0, he0⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
  let Φ := physicalRecoveryCLM n K ρ hρ hs e0 he0
  let U := (fixedEnsemble n K).unitary
  let σ := amplitudeCompressedReference n K cert
  obtain ⟨W, hi, hp, hm, he, hd⟩ := compressedAmplitudeWitness n hn K hη0 hη1 herr hA cert ρ hρ hs ht
  obtain ⟨hΦ, hΦt, hΦc⟩ := physicalRecovery_transport_capabilities n K ρ hρ hs e0 he0
  have hσ : AEStronglyMeasurable σ (normalizedMeasure n η) :=
    (photonCompressionCLM (ABModes n) K).continuous.comp_aestronglyMeasurable cert.reference_measurable
  have hσp : ∀ᵐ Λ ∂normalizedMeasure n η, Positive (σ Λ) :=
    cert.reference_positive.mono (fun _ h => photonCompressionCLM_positive _ _ h)
  have hσt : ∀ᵐ Λ ∂normalizedMeasure n η, realTrace (σ Λ) = 1 := by
    simpa only [σ, amplitudeCompressedReference, photonCompressionCLM_trace] using cert.reference_trace
  have result := controlledTransport n U Φ hΦ hΦt hΦc cert.width_measurable cert.width_positive
    hσ hσp hσt (canonicalDensity_integrable n K hA _) hi hp hm he hd
  have hinv (j : Flag n K) (z : Records n) :
      z ∈ A ↔ (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A := by
    simpa only [MeasurableEquiv.apply_symm_apply] using hAi ((fixedEnsemble n K).unitary j)
      ((recordAction n ((fixedEnsemble n K).unitary j)).symm z)
  have hactual (z : Records n) : controlledImage n U Φ (canonicalDensity n K A (ofPositive ρ hρ)) z =
      acceptedDensity n A (ofPositive ρ hρ) z :=
    controlledImage_canonicalDensity n K ρ hρ hs e0 he0 A hinv z
  refine ⟨controlledImage n U Φ W, fun Λ => discardedMap Φ (σ Λ),
    result.witness_integrable, result.witness_positive, result.witness_mass, ?_, ?_,
    result.component_measurable, result.component_normalized, ?_,
    result.reference_integrable, result.reference_positive, result.reference_mass, result.marginal_le⟩
  · simpa only [hactual, recordMeasure] using result.error_integrable
  · simpa only [hactual, recordMeasure] using result.error_le
  · exact transportedGaussianReference_fiber_integrable n cert.width_measurable cert.width_positive
      hσ hσp hσt (discardedMap Φ)

end CVQKD.Amplitude

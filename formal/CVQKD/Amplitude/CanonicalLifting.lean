import CVQKD.Amplitude.Certificate
import CVQKD.Amplitude.GaussianFrame
import CVQKD.Amplitude.Marginal

/-! Full-copy coherent synthesis for the actual canonical purification.
The only generic interface is instantiated by actualAmplitudeCertificates;
no trace-class completeness, mixture interpretation, or passing normalisation
is used in this bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration

theorem physicalAccepted_reconstruction {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (n : ℕ) (A : Set (Records n)) {a : P → ℂ} {φ : P → PhysicalSpace n} {ψ : PhysicalSpace n}
    (hi : Integrable (fun p => a p • φ p) μ) (he : (∫ p, a p • φ p ∂μ) = ψ) (z : Records n) :
    (∫ p, a p • acceptedAmplitude n A (physicalEveEquiv n (φ p)) z ∂μ) =
      acceptedAmplitude n A (physicalEveEquiv n ψ) z := by
  by_cases hz : z ∈ A
  · let M : PhysicalSpace n →L[ℂ] CanonicalCopy n :=
      ((Real.pi ^ n)⁻¹ : ℝ) • (eveBra (opticalCoherent (recordAmplitude n z.1 z.2))).comp
        (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
    simp only [acceptedAmplitude, Set.indicator_of_mem hz]
    change (∫ p, a p • M (φ p) ∂μ) = M ψ
    have h := M.integral_comp_comm hi
    simpa only [map_smul, he] using h
  · simp only [acceptedAmplitude, Set.indicator_of_notMem hz, smul_zero, integral_zero]

section GaussianReference
variable {P H : Type*} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem fullGaussianReference_joint_integrable (n : ℕ) {s : P → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ p ∂μ, 0 < s p) {σ : P → HermitianTC H}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ p ∂μ, Positive (σ p))
    (hσ1 : ∀ᵐ p ∂μ, realTrace (σ p) = 1) :
    Integrable (fun p : P × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by
  apply (integrable_gaussianDensity_joint n hs hs0).mono'
    ((measurable_gaussianDensity_comp n hs).aestronglyMeasurable.smul hσ.comp_fst)
  filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hs0,
    MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hσ0,
    MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hσ1] with p hp h0 h1
  change ‖gaussianDensity n (s p.1) p.2 • σ p.1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_nonneg n hp _),
    show ‖σ p.1‖ = realTrace (σ p.1) from h0.traceNorm_eq, h1, mul_one]

end GaussianReference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def canonicalAmplitude (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) : Records n → CanonicalCopy n :=
  acceptedAmplitude n A (physicalEveEquiv n (canonicalVector n K (inputMarginal n K (toTC ρ))))

theorem canonicalAmplitude_density (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    rankOneHermitian (canonicalAmplitude n K A ρ z) = acceptedDensity n A (canonicalInput n K ρ) z := by
  rw [canonicalAmplitude, acceptedAmplitude_density, canonicalInput]
  congr 1
  exact (sandwichMap_rankOneHermitian
    (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap _).symm

/-- Full canonical-copy witness, before extending the finite recovery
channel. The true accepted field and its mass are never rescaled. -/
theorem canonicalFullAmplitudeWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ W : Records n → HermitianTC (CanonicalCopy n),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧ (∀ z, z ∉ A → W z = 0) ∧
      Integrable (fun z => ‖acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z - W z‖)
        (recordMeasure n) ∧
      (∫ z, ‖acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * ε) ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)),
        operator (densityIntegral (fun x => W (x,y)) volume) ≤
          (deFinettiCoefficient n K η * (2 : ℝ) ^ b) •
            operator (mixedReference n η cert.width cert.reference y)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  let T := ofPositive ρ hρ
  obtain ⟨h, _hmem, _he, ha, hvi, hre, _hen, hac⟩ :=
    actualCanonical_reconstruction n hn K hη0 hη1 herr ρ hρ hs ht
  let a := fun Λ => inner ℂ (normalizedCoherent n Λ) h
  let v := fun p : ParameterMatrix × Records n => componentAmplitude n A p.1 p.2
  let w := fun p : ParameterMatrix × Records n => cert.witness p.1 p.2
  let v₀ := canonicalAmplitude n K A T
  have hv : MemLp v 2 ((normalizedMeasure n η).prod (recordMeasure n)) :=
    componentAmplitude_memLp_joint n hn hη0 hη1 hA
  have hw : MemLp w 2 ((normalizedMeasure n η).prod (recordMeasure n)) := cert.witness_memLp
  have hv₀ : MemLp v₀ 2 (recordMeasure n) := acceptedAmplitude_memLp n hA _
  have heq : synthesis a v (normalizedMeasure n η) =ᵐ[recordMeasure n] v₀ := by
    apply Eventually.of_forall
    intro z
    exact physicalAccepted_reconstruction n A hvi hre z
  have hm₀ : (∫ z, ‖v₀ z‖ ^ 2 ∂recordMeasure n) ≤ 1 := by
    have hmass := acceptedAmplitude_mass_le n hA
      (physicalEveEquiv n (canonicalVector n K (inputMarginal n K ρ)))
    rw [LinearIsometryEquiv.norm_map, inputCanonical_norm_sq n K ρ hρ hs] at hmass
    exact hmass.trans ht
  have hdiff := (memLp_two_iff_integrable_sq_norm (hv.sub hw).1).mp (hv.sub hw)
  change Integrable (fun p => ‖v p - w p‖ ^ 2)
    ((normalizedMeasure n η).prod (recordMeasure n)) at hdiff
  have herror : (∫ p, ‖v p - w p‖ ^ 2 ∂(normalizedMeasure n η).prod (recordMeasure n)) ≤ ε := by
    rw [integral_prod _ hdiff]
    calc
      _ ≤ ∫ _ : ParameterMatrix, ε ∂normalizedMeasure n η :=
        integral_mono_ae hdiff.integral_prod_left (integrable_const _) cert.component_error
      _ = ε := by simp
  have hc := gaussianCoefficient_pos n hn K hη0 hη1 herr
  obtain ⟨w₀, hw₀, hwm, _hwe, hei, he, hd, hsupport⟩ :=
    alignedField_lifting hc.le ha hac hv hw hv₀ heq hm₀ herror
  let W := fun z => rankOneHermitian (w₀ z)
  have hW : Integrable W (recordMeasure n) := integrable_rankOne_field hw₀
  have hWp : ∀ᵐ z ∂recordMeasure n, Positive (W z) :=
    Eventually.of_forall (fun _ => rankOneHermitian_positive _)
  have hfi := integrable_rankOne_field hw
  have hfp : ∀ᵐ p ∂(normalizedMeasure n η).prod (recordMeasure n), Positive (rankOneHermitian (w p)) :=
    Eventually.of_forall (fun _ => rankOneHermitian_positive _)
  have hri := fullGaussianReference_joint_integrable n cert.width_measurable cert.width_positive
    cert.reference_measurable cert.reference_positive cert.reference_trace
  have hrp : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      Positive (gaussianDensity n (cert.width p.1) p.2 • cert.reference p.1) := by
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.width_positive,
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.reference_positive] with p hp hσ
    exact hσ.smul (gaussianDensity_nonneg n hp p.2)
  refine ⟨W, hW, hWp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [W, rankOneHermitian_trace] using hwm
  · intro z hz
    change rankOneHermitian (w₀ z) = 0
    rw [hsupport z (fun Λ => cert.witness_support Λ z hz), rankOne_zero]
  · simpa only [v₀, canonicalAmplitude_density, W] using hei
  · simpa only [v₀, canonicalAmplitude_density, W] using he
  · apply averaged_marginal_domination hc.le (Real.rpow_nonneg (by norm_num) _) hW hWp hfi hfp hri hrp hd
    simpa only [map_smul, smul_smul, mul_comm] using cert.component_domination

end CVQKD.Amplitude

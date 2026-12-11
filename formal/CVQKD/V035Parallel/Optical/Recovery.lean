import CVQKD.VirtualSymmetry.ControlledTransportTheorem
import CVQKD.VirtualSymmetry.ControlledPhysicalTransport
import CVQKD.VirtualSymmetry.CanonicalComparison

/-!
The v0.35 recovery adapter uses the literal projection V†TV, without a
replacement state. Both honest records remain in the transported witness.
All recovery maps below are the existing constructed physical channels;
Eve is any complete separable complex Hilbert space.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.V035Parallel.Optical
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Purification CVQKD.Fock CVQKD.Invariant CVQKD.Heterodyne CVQKD.Operator

variable {H Q E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Literal projected compression from the manuscript. -/
def projectedCompression (V : Q →ₗᵢ[ℂ] H) : HermitianTC H →L[ℝ] HermitianTC Q :=
  sandwichCLM V.toContinuousLinearMap.adjoint

/-- Positivity of literal projection at every finite ancillary size. This
uses the full input Hilbert space and keeps all off-diagonal ancillary blocks. -/
theorem projectedCompression_amplification_positive {J : Type*} [Fintype J]
    (V : Q →ₗᵢ[ℂ] H) (T : TC (Blocks J H)) (hT : T.val.IsPositive) :
    (crossMap (onOutput V.toContinuousLinearMap.adjoint)
      (onOutput V.toContinuousLinearMap.adjoint) T).val.IsPositive :=
  sandwich_positive _ hT

/-- Each amplified block is exactly the same local projection. -/
theorem projectedCompression_amplification_block {J : Type*} [Fintype J]
    (V : Q →ₗᵢ[ℂ] H) (T : TC (Blocks J H)) (a b : J) :
    block (crossMap (onOutput V.toContinuousLinearMap.adjoint)
      (onOutput V.toContinuousLinearMap.adjoint) T) a b =
      crossMap V.toContinuousLinearMap.adjoint V.toContinuousLinearMap.adjoint (block T a b) :=
  block_outputCross _ _ T a b

theorem projectedCompression_positive (V : Q →ₗᵢ[ℂ] H)
    {T : HermitianTC H} (hT : Positive T) : Positive (projectedCompression V T) :=
  sandwichMap_positive _ hT

theorem projectedCompression_norm_le (V : Q →ₗᵢ[ℂ] H) (T : HermitianTC H) :
    ‖projectedCompression V T‖ ≤ ‖T‖ :=
  sandwichMap_contraction _ (by simpa using isometry_norm_le V) T

theorem projectedCompression_trace_le (V : Q →ₗᵢ[ℂ] H)
    {T : HermitianTC H} (hT : Positive T) :
    realTrace (projectedCompression V T) ≤ realTrace T := by
  rw [← (projectedCompression_positive V hT).traceNorm_eq, ← hT.traceNorm_eq]
  exact projectedCompression_norm_le V T

theorem projectedCompression_norm_sub_le (V : Q →ₗᵢ[ℂ] H) (T S : HermitianTC H) :
    ‖projectedCompression V T - projectedCompression V S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact projectedCompression_norm_le V (T - S)

theorem projectedCompression_densityIntegral {X : Type*} [MeasurableSpace X]
    [SeparableSpace H] [SeparableSpace Q] (V : Q →ₗᵢ[ℂ] H) {μ : Measure X}
    {f : X → HermitianTC H} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    projectedCompression V (densityIntegral f μ) =
      densityIntegral (fun x => projectedCompression V (f x)) μ :=
  sandwich_densityIntegral _ hf hp

/-- Finite-copy projection identifies the positive density integral with
an ordinary complete-space Bochner integral, without completing Eve. -/
theorem projectedCompression_finite_integral {X : Type*} [MeasurableSpace X]
    [SeparableSpace H] [SeparableSpace Q] [CompleteSpace (HermitianTC Q)]
    (V : Q →ₗᵢ[ℂ] H) {μ : Measure X} {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    projectedCompression V (densityIntegral f μ) = ∫ x, projectedCompression V (f x) ∂μ := by
  rw [projectedCompression_densityIntegral V hf hp]
  have h := densityIntegral_comp (ContinuousLinearMap.id ℝ (HermitianTC Q))
    ((projectedCompression V).integrable_comp hf)
    (hp.mono fun _ h => projectedCompression_positive V h)
  simpa only [ContinuousLinearMap.id_apply] using h

/-- Projection transports order on the genuine positive density integral. -/
theorem projectedCompression_marginal_le {X : Type*} [MeasurableSpace X]
    [SeparableSpace H] [SeparableSpace Q] (V : Q →ₗᵢ[ℂ] H) {μ : Measure X}
    {f : X → HermitianTC H} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (r : HermitianTC H) (d : ℝ)
    (hd : operator (densityIntegral f μ) ≤ d • operator r) :
    operator (densityIntegral (fun x => projectedCompression V (f x)) μ) ≤
      d • operator (projectedCompression V r) := by
  rw [← projectedCompression_densityIntegral V hf hp]
  have h := positiveMap_operator_mono (projectedCompression V).toLinearMap
    (fun _ h => projectedCompression_positive V h)
    (show operator (densityIntegral f μ) ≤ operator (d • r) by simpa using hd)
  simpa only [ContinuousLinearMap.coe_coe, map_smul] using h

/-- Projection contracts the integrated error on the full original record pair. -/
theorem projectedCompression_fullRecord_error (n : ℕ) (V : Q →ₗᵢ[ℂ] H)
    {f g : Records n → HermitianTC H}
    (hf : Integrable f (recordMeasure n)) (hg : Integrable g (recordMeasure n)) :
    (∫ z, ‖projectedCompression V (f z) - projectedCompression V (g z)‖ ∂recordMeasure n) ≤
      ∫ z, ‖f z - g z‖ ∂recordMeasure n := by
  exact integral_mono (((projectedCompression V).integrable_comp hf).sub
    ((projectedCompression V).integrable_comp hg)).norm (hf.sub hg).norm
    (fun z => projectedCompression_norm_sub_le V (f z) (g z))

/-- The projected full-record field cannot gain mass. -/
theorem projectedCompression_fullRecord_mass (n : ℕ) (V : Q →ₗᵢ[ℂ] H)
    {f : Records n → HermitianTC H} (hf : Integrable f (recordMeasure n))
    (hp : ∀ᵐ z ∂recordMeasure n, Positive (f z)) :
    (∫ z, realTrace (projectedCompression V (f z)) ∂recordMeasure n) ≤
      ∫ z, realTrace (f z) ∂recordMeasure n := by
  exact integral_mono_ae (traceCLM.integrable_comp ((projectedCompression V).integrable_comp hf))
    (traceCLM.integrable_comp hf) (hp.mono fun _ h => projectedCompression_trace_le V h)

set_option maxHeartbeats 1600000 in
/-- The original full canonical density is supported on the projected copy.
This equality is pointwise and retains the complete record pair. -/
theorem projectedCompression_canonicalDensity (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    projectedCompression (cutoffInclude (ABModes n) K)
      (acceptedDensity n A (canonicalInput n K ρ) z) = canonicalDensity n K A ρ z := by
  by_cases hz : z ∈ A
  · simp only [canonicalDensity, acceptedDensity, Set.indicator_of_mem hz, rawDensity, map_smul]
    congr 1
    apply operator_injective
    have h := photonCompression_measured_canonical n K
      (opticalCoherent (recordAmplitude n z.1 z.2)) (inputMarginal n K (toTC ρ))
    have he : toTC (projectedCompression (cutoffInclude (ABModes n) K)
        (sandwichMap (eveBra (opticalCoherent (recordAmplitude n z.1 z.2)))
          (canonicalInput n K ρ))) =
        rankOneTC
          (contractedVector (fun a : ABIndex n K =>
            opticalCoherent (recordAmplitude n z.1 z.2) a.val)
            (canonicalMatrix (physicalTwirl n K (inputMarginal n K (toTC ρ)))))
          (contractedVector (fun a : ABIndex n K =>
            opticalCoherent (recordAmplitude n z.1 z.2) a.val)
            (canonicalMatrix (physicalTwirl n K (inputMarginal n K (toTC ρ))))) := by
      change crossMap _ _ (crossMap _ _ (crossMap _ _ (rankOneTC _ _))) = _
      rw [crossMap_rankOne, crossMap_rankOne, crossMap_rankOne]
      congr 1 <;>
        change (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
          (eveBra _ (physicalEveEquiv n (physicalEmbed n K (vec _)))) = _
      all_goals
        rw [eveBra_physicalEmbed_vec]
        exact DFunLike.congr_fun (cutoffInclude (ABModes n) K).adjoint_comp_self
          (contractedVector (fun a : ABIndex n K =>
            opticalCoherent (recordAmplitude n z.1 z.2) a.val)
            (canonicalMatrix (physicalTwirl n K (inputMarginal n K (toTC ρ)))))
    exact congrArg (fun T => T.val) (he.trans h.symm)
  · simp only [canonicalDensity, acceptedDensity, Set.indicator_of_notMem hz, map_zero]

section SubnormalizedReference
variable {L I : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I] [SeparableSpace E]

/-- The Gaussian reference construction only needs trace at most one. -/
theorem subnormalizedGaussian_joint_integrable (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC H} (hσ : AEStronglyMeasurable σ μ)
    (hp : ∀ᵐ l ∂μ, Positive (σ l)) (ht : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by
  apply (integrable_gaussianDensity_joint n hs hs0).mono'
    ((measurable_gaussianDensity_comp n hs).aestronglyMeasurable.smul hσ.comp_fst)
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hp, quasiMeasurePreserving_fst.ae ht] with p hs' hp' ht'
  change ‖gaussianDensity n (s p.1) p.2 • σ p.1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_nonneg n hs' _), show ‖σ p.1‖ = realTrace (σ p.1) from hp'.traceNorm_eq]
  exact (mul_le_mul_of_nonneg_left ht' (gaussianDensity_nonneg n hs' _)).trans_eq (mul_one _)

/-- Exact Gaussian mixture after a finite-input recovery, for subnormalized components. -/
theorem subnormalizedGaussian_transport_eq (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hp : ∀ᵐ l ∂μ, Positive (σ l)) (ht : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC E)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) :
    ∀ᵐ y ∂volume, transportedGaussianReference n s σ μ Φ y =
      Φ (finiteGaussianReference n s σ μ y) := by
  filter_upwards [(subnormalizedGaussian_joint_integrable n hs hs0 hσ hp ht).prod_left_ae]
    with y hy
  have hp' : ∀ᵐ l ∂μ, Positive (Φ (gaussianDensity n (s l) y • σ l)) := by
    filter_upwards [hs0, hp] with l hl hpl
    exact hΦ _ (hpl.smul (gaussianDensity_nonneg n hl y))
  simpa only [transportedGaussianReference, finiteGaussianReference, map_smul] using
    densityIntegral_comp Φ hy hp'

/-- Subnormalized finite-source references have subnormalized total mass. -/
theorem subnormalizedGaussian_finite_properties (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hp : ∀ᵐ l ∂μ, Positive (σ l)) (ht : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    Integrable (finiteGaussianReference n s σ μ) volume ∧
    (∀ᵐ y ∂volume, Positive (finiteGaussianReference n s σ μ y)) ∧
    (∫ y, realTrace (finiteGaussianReference n s σ μ y) ∂volume) ≤ 1 := by
  have hi := subnormalizedGaussian_joint_integrable n hs hs0 hσ hp ht
  have hiR : Integrable (finiteGaussianReference n s σ μ) volume := hi.integral_prod_right
  have hjp := gaussian_reference_joint_positive n hs0 hp
  have hpf := Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hjp)
  have hpR : ∀ᵐ y ∂volume, Positive (finiteGaussianReference n s σ μ y) := by
    filter_upwards [hi.prod_left_ae, hpf] with y hiy hpy
    have he := densityIntegral_comp (ContinuousLinearMap.id ℝ (FiniteReference (I := I))) hiy hpy
    have hp' := densityIntegral_positive hiy hpy
    simp only [ContinuousLinearMap.id_apply] at he
    rw [he] at hp'
    exact hp'
  refine ⟨hiR, hpR, ?_⟩
  have htR : ∀ᵐ y ∂volume, realTrace (finiteGaussianReference n s σ μ y) ≤
      ∫ l, gaussianDensity n (s l) y ∂μ := by
    filter_upwards [hi.prod_left_ae,
      (integrable_gaussianDensity_joint n hs hs0).prod_left_ae] with y hiy hgy
    change traceCLM (∫ l, gaussianDensity n (s l) y • σ l ∂μ) ≤ _
    rw [← (traceCLM (H := EuclideanSpace ℂ I)).integral_comp_comm hiy]
    apply integral_mono_ae (traceCLM.integrable_comp hiy) hgy
    filter_upwards [hs0, ht] with l hsl htl
    simp only [map_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left htl (gaussianDensity_nonneg n hsl y)).trans_eq (mul_one _)
  exact (integral_mono_ae (traceCLM.integrable_comp hiR)
    (integrable_gaussianDensity_joint n hs hs0).integral_prod_right htR).trans_eq
    (integral_gaussianDensity_mixture n hs hs0)

/-- All output obligations refer to the same complete XYE field. -/
structure FullRecordProperties (n : ℕ) (μ : Measure L) (s : L → ℝ)
    (σPrime : L → HermitianTC E)
    (Ω W : Records n → HermitianTC E) (ε d : ℝ) : Prop where
  witness_integrable : Integrable W (recordMeasure n)
  witness_positive : ∀ᵐ z ∂recordMeasure n, Positive (W z)
  witness_mass : (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1
  error_integrable : Integrable (fun z => ‖Ω z - W z‖) (recordMeasure n)
  error_le : (∫ z, ‖Ω z - W z‖ ∂recordMeasure n) ≤ ε
  component_measurable : AEStronglyMeasurable σPrime μ
  component_subnormalized : ∀ᵐ l ∂μ, Positive (σPrime l) ∧ realTrace (σPrime l) ≤ 1
  reference_fiber_integrable : ∀ᵐ y ∂(volume : Measure (Outcome n)),
    Integrable (fun l => gaussianDensity n (s l) y • σPrime l) μ
  reference_integrable : Integrable
    (fun y => densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ) volume
  reference_positive : ∀ᵐ y ∂(volume : Measure (Outcome n)),
    Positive (densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ)
  reference_mass : (∫ y : Outcome n,
    realTrace (densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ) ∂volume) ≤ 1
  marginal_le : ∀ᵐ y ∂(volume : Measure (Outcome n)),
    operator (densityIntegral (fun x => W (x,y)) volume) ≤
      d • operator (densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ)

variable {J : Type*} [Fintype J]

/-- Recovery and inverse rotations transport an arbitrary finite-copy resource.
Only the finite canonical input is finite dimensional; Eve is unrestricted. -/
theorem subnormalized_fullRecord_transport (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (hΦt : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    (hΦc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσp : ∀ᵐ l ∂μ, Positive (σ l)) (hσt : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    {ω w : Records n → FiniteReference (I := I)}
    (hω : Integrable ω (recordMeasure n)) (hw : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ z ∂recordMeasure n, Positive (w z))
    (hwm : (∫ z, realTrace (w z) ∂recordMeasure n) ≤ 1)
    {ε d : ℝ} (hε : (∫ z, ‖ω z - w z‖ ∂recordMeasure n) ≤ ε)
    (hd : ∀ᵐ y ∂volume, operator (∫ x, w (x,y) ∂volume) ≤
      d • operator (finiteGaussianReference n s σ μ y)) :
    FullRecordProperties n μ s (fun l => discardedMap Φ (σ l))
      (controlledImage n U Φ ω) (controlledImage n U Φ w) ε d := by
  have hDp : ∀ T, Positive T → Positive (discardedMap Φ T) :=
    fun _ h => discardedMap_positive Φ hΦ h
  have hDt : ∀ T, Positive T → realTrace (discardedMap Φ T) = realTrace T :=
    fun _ h => discardedMap_trace Φ hΦt h
  have hi := subnormalizedGaussian_joint_integrable n hs hs0 hσ hσp hσt
  obtain ⟨hiR, hpR, htR⟩ := subnormalizedGaussian_finite_properties n hs hs0 hσ hσp hσt
  have heR := subnormalizedGaussian_transport_eq n hs hs0 hσ hσp hσt (discardedMap Φ) hDp
  have hiR' : Integrable (transportedGaussianReference n s σ μ (discardedMap Φ)) volume :=
    ((discardedMap Φ).integrable_comp hiR).congr (heR.mono fun _ h => h.symm)
  have hpR' : ∀ᵐ y ∂volume, Positive (transportedGaussianReference n s σ μ (discardedMap Φ) y) := by
    filter_upwards [heR, hpR] with y he hp
    rw [he]
    exact hDp _ hp
  have htR' : (∫ y, realTrace (transportedGaussianReference n s σ μ (discardedMap Φ) y)
      ∂volume) ≤ 1 := by
    calc
      _ = ∫ y, realTrace (finiteGaussianReference n s σ μ y) ∂volume := by
        apply integral_congr_ae
        filter_upwards [heR, hpR] with y he hp
        rw [he, hDt _ hp]
      _ ≤ 1 := htR
  refine
    { witness_integrable := controlledImage_integrable n U Φ hw
      witness_positive := controlledImage_positive n U Φ hΦ hwp
      witness_mass := ?_
      error_integrable := ((controlledImage_integrable n U Φ hω).sub
        (controlledImage_integrable n U Φ hw)).norm
      error_le := (controlledImage_error_integral_le n U Φ hΦ hΦt hΦc hω hw).trans hε
      component_measurable := (discardedMap Φ).continuous.comp_aestronglyMeasurable hσ
      component_subnormalized := ?_
      reference_fiber_integrable := ?_
      reference_integrable := hiR'
      reference_positive := hpR'
      reference_mass := htR'
      marginal_le := ?_ }
  · rw [show recordMeasure n = volume.prod volume from rfl,
      controlledImage_trace_integral n U Φ hΦt hw hwp]
    exact hwm
  · filter_upwards [hσp, hσt] with l hp ht
    exact ⟨hDp _ hp, (hDt _ hp).le.trans ht⟩
  · filter_upwards [hi.prod_left_ae] with y hy
    simpa only [map_smul] using (discardedMap Φ).integrable_comp hy
  · have h := controlledImage_marginal_le n U Φ hΦ hΦc hw hwp
      (finiteGaussianReference n s σ μ)
      (fun j y => finiteGaussianReference_invariant n s σ μ (U j) y) d hd
    filter_upwards [h, heR] with y hy he
    rw [← he] at hy
    exact hy

/-- The actual recovery channel discharges every abstract map capability.
The finite witness is expected to be the projection of the coherently
synthesized full-copy witness; it is never replaced by a mixture here. -/
theorem recover_original_joint_records [Nontrivial E]
    (n K : ℕ) (A : Set (Records n)) (hA : MeasurableSet A)
    (hAi : AcceptanceInvariant n A)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hρs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (e0 : E) (he0 : ‖e0‖ = 1)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC (ABFinite n K)} (hσ : AEStronglyMeasurable σ μ)
    (hσp : ∀ᵐ l ∂μ, Positive (σ l)) (hσt : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    {w : Records n → HermitianTC (ABFinite n K)}
    (hw : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ z ∂recordMeasure n, Positive (w z))
    (hwm : (∫ z, realTrace (w z) ∂recordMeasure n) ≤ 1)
    {ε d : ℝ}
    (hε : (∫ z, ‖canonicalDensity n K A (ofPositive ρ hρ) z - w z‖ ∂recordMeasure n) ≤ ε)
    (hd : ∀ᵐ y ∂volume, operator (∫ x, w (x,y) ∂volume) ≤
      d • operator (finiteGaussianReference n s σ μ y)) :
    let Φ := physicalRecoveryCLM n K ρ hρ hρs e0 he0
    FullRecordProperties n μ s (fun l => discardedMap Φ (σ l))
      (acceptedDensity n A (ofPositive ρ hρ))
      (controlledImage n (fixedEnsemble n K).unitary Φ w) ε d := by
  let Φ := physicalRecoveryCLM n K ρ hρ hρs e0 he0
  obtain ⟨hΦ, hΦt, hΦc⟩ := physicalRecovery_transport_capabilities n K ρ hρ hρs e0 he0
  have h := subnormalized_fullRecord_transport n (fixedEnsemble n K).unitary Φ
    hΦ hΦt hΦc hs hs0 hσ hσp hσt
    (canonicalDensity_integrable n K hA _) hw hwp hwm hε hd
  have hinv (j : Flag n K) (z : Records n) : z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A := by
    simpa only [MeasurableEquiv.apply_symm_apply] using
      hAi ((fixedEnsemble n K).unitary j)
        ((recordAction n ((fixedEnsemble n K).unitary j)).symm z)
  have he : controlledImage n (fixedEnsemble n K).unitary Φ
      (canonicalDensity n K A (ofPositive ρ hρ)) = acceptedDensity n A (ofPositive ρ hρ) := by
    funext z
    exact controlledImage_canonicalDensity n K ρ hρ hρs e0 he0 A hinv z
  rwa [he] at h

set_option maxHeartbeats 1200000 in
/-- Literal v0.35 projected recovery of a synthesized resource on the full
canonical copy. No component certificate is constructed or presumed by this
lemma: the full-copy resource hypotheses are its explicit input boundary. -/
theorem recover_projected_joint_records [Nontrivial E]
    (n K : ℕ) (A : Set (Records n)) (hA : MeasurableSet A)
    (hAi : AcceptanceInvariant n A)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hρs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (e0 : E) (he0 : ‖e0‖ = 1)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC (CanonicalCopy n)} (hσ : AEStronglyMeasurable σ μ)
    (hσp : ∀ᵐ l ∂μ, Positive (σ l)) (hσt : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    {w : Records n → HermitianTC (CanonicalCopy n)}
    (hw : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ z ∂recordMeasure n, Positive (w z))
    (hwm : (∫ z, realTrace (w z) ∂recordMeasure n) ≤ 1)
    {ε d : ℝ}
    (hε : (∫ z, ‖acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z - w z‖
      ∂recordMeasure n) ≤ ε)
    (hd : ∀ᵐ y ∂volume, operator (densityIntegral (fun x => w (x,y)) volume) ≤
      d • operator (densityIntegral (fun l => gaussianDensity n (s l) y • σ l) μ)) :
    let P := projectedCompression (cutoffInclude (ABModes n) K)
    let Φ := physicalRecoveryCLM n K ρ hρ hρs e0 he0
    FullRecordProperties n μ s (fun l => discardedMap Φ (P (σ l)))
      (acceptedDensity n A (ofPositive ρ hρ))
      (controlledImage n (fixedEnsemble n K).unitary Φ (fun z => P (w z))) ε d := by
  let V := cutoffInclude (ABModes n) K
  let P := projectedCompression V
  have hσp' : ∀ᵐ l ∂μ, Positive (P (σ l)) :=
    hσp.mono fun _ h => projectedCompression_positive V h
  have hσt' : ∀ᵐ l ∂μ, realTrace (P (σ l)) ≤ 1 := by
    filter_upwards [hσp, hσt] with l hp ht
    exact (projectedCompression_trace_le V hp).trans ht
  have hiω := integrable_acceptedDensity n hA (canonicalInput n K (ofPositive ρ hρ))
  have hε' : (∫ z, ‖canonicalDensity n K A (ofPositive ρ hρ) z - P (w z)‖
      ∂recordMeasure n) ≤ ε := by
    have h := (projectedCompression_fullRecord_error n V hiω hw).trans hε
    simpa only [V, P, projectedCompression_canonicalDensity] using h
  have hdm : ∀ᵐ y ∂volume, operator (∫ x, P (w (x,y)) ∂volume) ≤
      d • operator (finiteGaussianReference n s (fun l => P (σ l)) μ y) := by
    have hiσ := subnormalizedGaussian_joint_integrable n hs hs0 hσ hσp hσt
    have hpf : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, Positive (w (x,y)) :=
      Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hwp)
    filter_upwards [hw.prod_left_ae, hpf, hiσ.prod_left_ae, hd] with y hiy hpy hiσy hdy
    have hpσy : ∀ᵐ l ∂μ, Positive (gaussianDensity n (s l) y • σ l) := by
      filter_upwards [hs0, hσp] with l hsl hpl
      exact hpl.smul (gaussianDensity_nonneg n hsl y)
    have h := positiveMap_operator_mono P.toLinearMap
      (fun _ h => projectedCompression_positive V h)
      (show operator (densityIntegral (fun x => w (x,y)) volume) ≤
        operator (d • densityIntegral (fun l => gaussianDensity n (s l) y • σ l) μ) by
          simpa only [map_smul] using hdy)
    have hleft := projectedCompression_finite_integral V hiy hpy
    have hright := projectedCompression_finite_integral V hiσy hpσy
    simpa only [ContinuousLinearMap.coe_coe, map_smul, P, hleft, hright,
      finiteGaussianReference] using h
  exact recover_original_joint_records n K A hA hAi ρ hρ hρs e0 he0
    hs hs0 (P.continuous.comp_aestronglyMeasurable hσ) hσp' hσt'
    (P.integrable_comp hw) (hwp.mono fun _ h => projectedCompression_positive V h)
    ((projectedCompression_fullRecord_mass n V hw hwp).trans hwm) hε' hdm

end SubnormalizedReference
end CVQKD.V035Parallel.Optical

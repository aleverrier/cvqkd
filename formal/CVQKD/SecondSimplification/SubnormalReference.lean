import CVQKD.SecondSimplification.TraceNormIntegration
import CVQKD.Parallel.Reconciliation.PrehashReference

/-! The literal Gaussian and finite-announcement reference laws for positive
fields with trace at most one. No component or flag is normalised. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] [SeparableSpace E] in
/-- Joint trace-norm integrability uses the scalar Gaussian mass exactly one.
This does not restrict Eve to a finite-dimensional operator image. -/
theorem gaussianEveJoint_integrable_subnormal (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by
  apply (integrable_gaussianDensity_joint n hs hs0).mono'
    ((measurable_gaussianDensity_comp n hs).aestronglyMeasurable.smul hσ.comp_fst)
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0, quasiMeasurePreserving_fst.ae hσ1] with p hp h0 h1
  change ‖gaussianDensity n (s p.1) p.2 • σ p.1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_nonneg n hp _),
    show ‖σ p.1‖ = realTrace (σ p.1) from h0.traceNorm_eq]
  exact mul_le_of_le_one_right (gaussianDensity_nonneg n hp _) h1

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The genuine arbitrary-Eve Gaussian mixture is trace-norm integrable. -/
theorem gaussianEveReference_integrable_subnormal (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    Integrable (gaussianEveReference n s σ μ) volume :=
  densityIntegral_integrable_right
    (gaussianEveJoint_integrable_subnormal n hs hs0 hσ hσ0 hσ1).swap
    (measurePreserving_swap.quasiMeasurePreserving.ae
      (gaussianEveJoint_positive n hs0 hσ0))

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem gaussianEveReference_positive_subnormal (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (gaussianEveReference n s σ μ y) := by
  have hp := Measure.ae_ae_of_ae_prod
    (measurePreserving_swap.quasiMeasurePreserving.ae (gaussianEveJoint_positive n hs0 hσ0))
  filter_upwards [(gaussianEveJoint_integrable_subnormal n hs hs0 hσ hσ0 hσ1).prod_left_ae, hp]
    with y hy hpy
  exact densityIntegral_positive hy hpy

omit [Fintype C] [SeparableSpace E] in
theorem announcementEve_integrable_subnormal (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (c : C) :
    Integrable (fun l => gaussianCellMass n announce (s l) c • σ l) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_gaussianCellMass_comp n ha hs c).aestronglyMeasurable.smul hσ)
  filter_upwards [hs0, hσ0, hσ1] with l hl h0 h1
  change ‖gaussianCellMass n announce (s l) c • σ l‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianCellMass_nonneg n announce hl c),
    show ‖σ l‖ = realTrace (σ l) from h0.traceNorm_eq]
  exact (mul_le_of_le_one_right (gaussianCellMass_nonneg n announce hl c) h1).trans
    (gaussianCellMass_le_one n ha hl c)

omit [Fintype C] in
theorem announcementEve_positive_subnormal (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (c : C) :
    Positive (announcementEveReference n announce s σ μ c) := by
  apply densityIntegral_positive (announcementEve_integrable_subnormal n ha hs hs0 hσ hσ0 hσ1 c)
  filter_upwards [hs0, hσ0] with l hl h0
  exact h0.smul (gaussianCellMass_nonneg n announce hl c)

/-- The actual cell mixture preserves the auxiliary reference mass exactly. -/
theorem announcementEve_trace_subnormal (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∑ c, realTrace (announcementEveReference n announce s σ μ c)) = ∫ l, realTrace (σ l) ∂μ := by
  have hi (c : C) := announcementEve_integrable_subnormal n ha hs hs0 hσ hσ0 hσ1 c
  have hp (c : C) : ∀ᵐ l ∂μ, Positive (gaussianCellMass n announce (s l) c • σ l) := by
    filter_upwards [hs0, hσ0] with l hl h0
    exact h0.smul (gaussianCellMass_nonneg n announce hl c)
  calc
    _ = ∑ c, ∫ l, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ := by
      apply Finset.sum_congr rfl
      intro c _
      exact densityIntegral_trace (hi c) (hp c)
    _ = ∫ l, ∑ c, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ :=
      (integral_finsetSum _ (fun c _ => traceCLM.integrable_comp (hi c))).symm
    _ = ∫ l, realTrace (σ l) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs0] with l hl
      simp only [map_smul, smul_eq_mul, ← Finset.sum_mul, sum_gaussianCellMass n ha hl, one_mul]

omit [Fintype C] in
/-- Announcement-cell integration commutes with the Gaussian-Eve mixture.
Both sides are actual positive density integrals. -/
theorem gaussianEve_announcement_cell_subnormal (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (c : C) :
    densityIntegral ({y | announce y = c}.indicator (gaussianEveReference n s σ μ)) volume =
      announcementEveReference n announce s σ μ c := by
  let g : L × Outcome n → HermitianTC E :=
    fun p => if announce p.2 = c then gaussianDensity n (s p.1) p.2 • σ p.1 else 0
  have hc : MeasurableSet {p : L × Outcome n | announce p.2 = c} :=
    (measurableSet_singleton c).preimage (ha.comp measurable_snd)
  have hi : Integrable g (μ.prod volume) := by
    exact (gaussianEveJoint_integrable_subnormal n hs hs0 hσ hσ0 hσ1).indicator hc
  have hp : ∀ᵐ p ∂μ.prod volume, Positive (g p) := by
    filter_upwards [gaussianEveJoint_positive n hs0 hσ0] with p h
    dsimp [g]
    split_ifs
    · exact h
    · exact positive_zero
  have hright : (fun y => densityIntegral (fun l => g (l,y)) μ) =
      {y | announce y = c}.indicator (gaussianEveReference n s σ μ) := by
    funext y
    by_cases hy : announce y = c
    · simp [g, hy, gaussianEveReference]
    · simp [g, hy]
  rw [← hright, densityIntegral_fubini_symm hi hp, CVQKD.SecondSimplification.densityIntegral_fubini hi hp]
  apply densityIntegral_congr_ae
  filter_upwards [hs0, hσ0] with l hl h0
  change densityIntegral (fun y => if announce y = c then
    gaussianDensity n (s l) y • σ l else 0) volume =
      gaussianCellMass n announce (s l) c • σ l
  have he : (fun y => if announce y = c then gaussianDensity n (s l) y • σ l else 0) =
      (fun y => gaussianCellDensity n announce (s l) c y • σ l) := by
    funext y
    simp only [gaussianCellDensity]
    split_ifs <;> simp
  rw [he]
  exact densityIntegral_smul_fixed (σ l) h0 (integrable_gaussianCellDensity n ha hl c)
    (Eventually.of_forall (gaussianCellDensity_nonneg n announce hl c))

/-- Total announcement reference mass is at most one, including zero. -/
theorem announcementEve_trace_le_one (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∑ c, realTrace (announcementEveReference n announce s σ μ c)) ≤ 1 := by
  rw [announcementEve_trace_subnormal n ha hs hs0 hσ hσ0 hσ1]
  have hi : Integrable σ μ := (integrable_const (1 : ℝ)).mono' hσ (by
    filter_upwards [hσ0, hσ1] with l hp ht
    exact hp.traceNorm_eq.trans_le ht)
  have h := integral_mono_ae (traceCLM.integrable_comp hi) (integrable_const (1 : ℝ)) hσ1
  change (∫ l, realTrace (σ l) ∂μ) ≤ ∫ _l : L, (1 : ℝ) ∂μ at h
  simpa using h

end CVQKD.SecondSimplification

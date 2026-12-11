import CVQKD.SecondSimplification.SubnormalReference
import CVQKD.Parallel.Reconciliation.PrehashProtocol

/-! Actual soft announcements and finite public leakage for subnormalised
positive references. Seed laws and the parameter measure remain probabilities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- The literal soft map transports the existing YE reference domination
from an explicit full XYE witness. The coefficient is exactly A / 2^(2*n). -/
theorem softDensity_domination_subnormal (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (A : ℝ)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => w (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (z : RawTargets n) (c : Announcement n q) :
    operator (densityIntegral (softDensity n hn q w z c) (recordMeasure n)) ≤
      (A / (2 : ℝ) ^ (2 * n)) • operator (softReference n hn q s σ μ c) := by
  let k : Outcome n → ℝ := fun y => if announce n hn q z y = c then 1 else 0
  have hc : MeasurableSet {y : Outcome n | announce n hn q z y = c} :=
    (measurableSet_singleton c).preimage (measurable_announce n hn q z)
  have hk : Measurable k := Measurable.ite hc measurable_const measurable_const
  have hk0 : ∀ y, 0 ≤ k y := by intro y; dsimp [k]; split_ifs <;> norm_num
  have hk1 : ∀ y, k y ≤ 1 := by intro y; dsimp [k]; split_ifs <;> norm_num
  have hout := fullCell_domination k hk hk0 hk1 hwi hwp
    (gaussianEveReference_integrable_subnormal n hs hs0 hσ hσ0 hσ1)
    (gaussianEveReference_positive_subnormal n hs hs0 hσ hσ0 hσ1) A hdom
  have href : densityIntegral (selectedDensity k (gaussianEveReference n s σ μ)) volume =
      softReference n hn q s σ μ c := by
    have he : selectedDensity k (gaussianEveReference n s σ μ) =
        {y | announce n hn q z y = c}.indicator (gaussianEveReference n s σ μ) := by
      funext y
      by_cases hy : announce n hn q z y = c <;> simp [selectedDensity, k, hy]
    rw [he, gaussianEve_announcement_cell_subnormal n (measurable_announce n hn q z) hs hs0 hσ hσ0 hσ1]
    apply densityIntegral_congr_ae
    exact Eventually.of_forall fun l => by
      simp only [gaussianCellMass_announce, referenceMass]
  rw [href] at hout
  have hi : Integrable (fun xy : Records n => k xy.2 • w xy) (recordMeasure n) :=
    selectedDensity_integrable (hk.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun xy => hk0 xy.2))
      (Eventually.of_forall (fun xy => hk1 xy.2)) hwi
  have hp : ∀ᵐ xy ∂recordMeasure n, Positive (k xy.2 • w xy) :=
    hwp.mono fun xy h => h.smul (hk0 xy.2)
  have he : softDensity n hn q w z c =
      (fun xy => ((2 : ℝ) ^ (2 * n))⁻¹ • (k xy.2 • w xy)) := by
    funext xy
    by_cases hxy : announce n hn q z xy.2 = c <;> simp [softDensity, k, hxy]
  rw [he, densityIntegral_smul hi hp (by positivity), map_smul]
  have h := smul_le_smul_of_nonneg_left hout (by positivity : 0 ≤ ((2 : ℝ) ^ (2 * n))⁻¹)
  simpa only [fullCell, recordMeasure, smul_smul, div_eq_mul_inv, mul_comm] using h

omit [SeparableSpace E] in
/-- Independent seed attachment and uniform finite message allocation preserve
exactly the reference's mass, even when that mass is zero. -/
theorem leakedReference_trace_mass {C F M : Type*} [Fintype C] [Fintype F]
    [Fintype M] [Nonempty M] (p : F → ℝ) (σ : C → HermitianTC E)
    (hp1 : ∑ f, p f = 1) :
    (∑ c, ∑ f, ∑ m : M, realTrace (leakedReference p σ c f m)) = ∑ c, realTrace (σ c) := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [leakedReference, map_smul, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have he (c : C) (f : F) :
      (Fintype.card M : ℝ) * (p f / Fintype.card M * realTrace (σ c)) =
        p f * realTrace (σ c) := by field_simp
  simp_rw [he, ← Finset.sum_mul, hp1, one_mul]

end CVQKD.SecondSimplification
namespace CVQKD.Parallel.Reconciliation.ReconciliationProtocol
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.SecondSimplification ContinuousLinearMap
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : ReconciliationProtocol n m r q F)
  {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [MeasurableSpace F] [MeasurableSingletonClass F] in
theorem prehashReference_positive_subnormal {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (Q : P.PublicTranscript) :
    Positive (P.prehashReference s σ μ Q) := by
  apply leakedReference_positive _ _ P.seed_nonneg
  intro c
  exact announcementEve_positive_subnormal n (measurable_canonicalAnnounce n P.divisible q)
    hs hs0 hσ hσ0 hσ1 c

omit [MeasurableSpace F] [MeasurableSingletonClass F] in
theorem prehashReference_trace_subnormal {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∑ Q, realTrace (P.prehashReference s σ μ Q)) ≤ 1 := by
  have h := leakedReference_trace_mass (M := P.LeakedMessage) P.seedProbability
    (softReference n P.divisible q s σ μ) P.seed_sum
  have ht := announcementEve_trace_le_one n (measurable_canonicalAnnounce n P.divisible q)
    hs hs0 hσ hσ0 hσ1
  simpa only [prehashReference, PublicTranscript, LeakedMessage, Fintype.sum_prod_type] using h.trans_le ht

theorem goodKernel_domination_subnormal {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (A : ℝ)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => w (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (z : RawTargets n) (Q : P.PublicTranscript) :
    operator (P.goodKernel.mapDensity w (recordMeasure n) (z,Q)) ≤
      P.prehashCoefficient A • operator (P.prehashReference s σ μ Q) := by
  rcases Q with ⟨c,f,msg⟩
  rw [P.goodKernel_eq_leakedOutput hwi hwp z c f msg]
  have h := leakedOutput_domination P.seedProbability P.seed_nonneg P.goodSelection
    (fun z c f msg => (P.goodSelection_measurable z c f msg).aestronglyMeasurable)
    (fun z c f msg => Eventually.of_forall (P.goodSelection_nonneg z c f msg))
    (fun z c f msg => Eventually.of_forall (P.goodSelection_le_one z c f msg))
    (softDensity n P.divisible q w)
    (softDensity_integrable n P.divisible q hwi)
    (softDensity_positive n P.divisible q hwp)
    (softReference n P.divisible q s σ μ) (A / (2 : ℝ) ^ (2*n))
    (softDensity_domination_subnormal n P.divisible q hs hs0 hσ hσ0 hσ1 hwi hwp A hdom) z c f msg
  convert h using 1
  congr 1
  rw [P.leakedMessage_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat, prehashCoefficient]
  ring

theorem fullWitness_prehash_subnormal {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (A δ : ℝ) (herr : (∫ xy, ‖real xy - witness xy‖ ∂recordMeasure n) ≤ δ)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y)) :
    (∀ Q, Positive (P.prehashReference s σ μ Q)) ∧
    (∑ Q, realTrace (P.prehashReference s σ μ Q)) ≤ 1 ∧
    (∀ i, Positive (P.goodKernel.mapDensity witness (recordMeasure n) i)) ∧
    (∑ i, realTrace (P.goodKernel.mapDensity witness (recordMeasure n) i)) ≤ 1 ∧
    (∀ z Q, operator (P.goodKernel.mapDensity witness (recordMeasure n) (z,Q)) ≤
      P.prehashCoefficient A • operator (P.prehashReference s σ μ Q)) ∧
    (∑ i, ‖P.goodKernel.mapDensity real (recordMeasure n) i -
      P.goodKernel.mapDensity witness (recordMeasure n) i‖) ≤ δ := by
  exact ⟨P.prehashReference_positive_subnormal hs hs0 hσ hσ0 hσ1,
    P.prehashReference_trace_subnormal hs hs0 hσ hσ0 hσ1,
    P.goodKernel.mapDensity_positive hw hwp,
    (P.goodKernel.mapDensity_trace_le hw hwp).trans hwm,
    P.goodKernel_domination_subnormal hs hs0 hσ hσ0 hσ1 hw hwp A hdom,
    P.goodKernel_error_le real witness hr hw hrp hwp δ herr⟩


end CVQKD.Parallel.Reconciliation.ReconciliationProtocol

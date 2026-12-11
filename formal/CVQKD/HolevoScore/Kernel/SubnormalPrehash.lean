import CVQKD.SecondSimplification.SubnormalPrehash
import CVQKD.HolevoScore.Kernel.Output
import CVQKD.HolevoScore.Kernel.Prehash
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.SecondSimplification ContinuousLinearMap
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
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


end CVQKD.HolevoScore.KernelProtocol

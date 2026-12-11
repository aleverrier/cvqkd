import CVQKD.Parallel.Reconciliation.PrehashActual
import CVQKD.Parallel.Reconciliation.ProtocolKernel
import CVQKD.Parallel.Reconciliation.PrehashBlocks

/-! The actual good accepted pre-hashing witness: one full-record kernel is
used for the real state and witness, while its operator bound follows from the
literal soft reference law and finite syndrome/tag leakage. No hashing theorem
or secrecy-distance composition is included. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
namespace ReconciliationProtocol

variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : ReconciliationProtocol n m r q F)
  {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Exactly the data-dependent messages sent after C0. Unit ready/accept flags
record their fixed accepted-branch values and contribute no cardinality. -/
abbrev LeakedMessage (_P : ReconciliationProtocol n m r q F) :=
  Syndrome m × VerificationTag r × Unit × Unit

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem leakedMessage_card : Fintype.card P.LeakedMessage = 2 ^ (m + r) := by
  simp [LeakedMessage, pow_add]

/-- Actual good selection after the full soft honest extension. The finite
message is constrained to the literal syndrome and verification tag. -/
def goodSelection (z : RawTargets n) (_c : Announcement n q) (f : F)
    (msg : P.LeakedMessage) (xy : Records n) : ℝ :=
  if P.goodAccepted z xy ∧ P.syndrome z = msg.1 ∧ P.verification f z = msg.2.1 then 1 else 0

set_option linter.unusedSectionVars false in
theorem goodSelection_measurable (z : RawTargets n) (c : Announcement n q)
    (f : F) (msg : P.LeakedMessage) : Measurable (P.goodSelection z c f msg) := by
  apply Measurable.ite
  · exact (P.measurableSet_goodAccepted z).inter (MeasurableSet.const _)
  · exact measurable_const
  · exact measurable_const

set_option linter.unusedSectionVars false in
theorem goodSelection_nonneg (z : RawTargets n) (c : Announcement n q)
    (f : F) (msg : P.LeakedMessage) (xy : Records n) : 0 ≤ P.goodSelection z c f msg xy := by
  unfold goodSelection
  split_ifs <;> norm_num

set_option linter.unusedSectionVars false in
theorem goodSelection_le_one (z : RawTargets n) (c : Announcement n q)
    (f : F) (msg : P.LeakedMessage) (xy : Records n) : P.goodSelection z c f msg xy ≤ 1 := by
  unfold goodSelection
  split_ifs <;> norm_num

/-- Exact identification of the concrete good kernel with selection of the
full continuous soft extension. X and Y remain present until this integral. -/
theorem goodKernel_eq_leakedOutput
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (z : RawTargets n) (c : Announcement n q) (f : F) (msg : P.LeakedMessage) :
    P.goodKernel.mapDensity w (recordMeasure n) (z,c,f,msg) =
      leakedOutput P.seedProbability P.goodSelection
        (softDensity n P.divisible q w) (recordMeasure n) z c f msg := by
  have hi := selectedDensity_integrable (P.goodSelection_measurable z c f msg).aestronglyMeasurable
    (Eventually.of_forall (P.goodSelection_nonneg z c f msg))
    (Eventually.of_forall (P.goodSelection_le_one z c f msg))
    (softDensity_integrable n P.divisible q hwi z c)
  have hp := selectedDensity_positive
    (Eventually.of_forall (P.goodSelection_nonneg z c f msg))
    (softDensity_positive n P.divisible q hwp z c)
  change densityIntegral (selectedDensity (P.goodKernel.weight (z,c,f,msg)) w) (recordMeasure n) =
    P.seedProbability f • densityIntegral
      (selectedDensity (P.goodSelection z c f msg) (softDensity n P.divisible q w z c))
      (recordMeasure n)
  rw [← densityIntegral_smul hi hp (P.seed_nonneg f)]
  apply densityIntegral_congr_ae
  apply Eventually.of_forall
  intro xy
  rcases msg with ⟨s,t,u,v⟩
  change P.goodKernel.weight (z,c,f,s,t,u,v) xy • w xy = _
  rw [show P.goodKernel.weight (z,c,f,s,t,u,v) xy = _ from
    P.goodKernel_weight z c f s t u v xy]
  by_cases hg : P.goodAccepted z xy <;>
    by_cases hc : announce n P.divisible q z xy.2 = c <;>
    by_cases hs : P.syndrome z = s <;>
    by_cases ht : P.verification f z = t <;>
    simp [selectedDensity, goodSelection, softDensity, hg, hc, hs, ht, smul_smul, mul_comm]

/-- Constructed reference on the entire pre-hashing public transcript. -/
def prehashReference (s : L → ℝ) (σ : L → HermitianTC E) (μ : Measure L)
    (Q : P.PublicTranscript) : HermitianTC E :=
  leakedReference (M := P.LeakedMessage) P.seedProbability
    (softReference n P.divisible q s σ μ) Q.1 Q.2.1 Q.2.2

set_option linter.unusedSectionVars false in
theorem prehashReference_positive {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (Q : P.PublicTranscript) :
    Positive (P.prehashReference s σ μ Q) := by
  apply leakedReference_positive _ _ P.seed_nonneg
  intro c
  exact announcementEve_positive n (measurable_canonicalAnnounce n P.divisible q)
    hs hs0 hσ hσ0 hσ1 c

set_option linter.unusedSectionVars false in
theorem prehashReference_trace {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    (∑ Q, realTrace (P.prehashReference s σ μ Q)) = 1 := by
  have h := leakedReference_trace (M := P.LeakedMessage) P.seedProbability
    (softReference n P.divisible q s σ μ) P.seed_sum
    (softReference_trace n P.divisible q hs hs0 hσ hσ0 hσ1)
  simpa only [prehashReference, PublicTranscript, LeakedMessage, Fintype.sum_prod_type] using h

/-- Exact fixed-length coefficient, written without truncated natural-number
subtraction when `m+r < 2*n`. -/
def prehashCoefficient (_P : ReconciliationProtocol n m r q F) (A : ℝ) : ℝ := A * (2 : ℝ) ^ (m+r) / (2 : ℝ) ^ (2*n)

set_option linter.unusedSectionVars false in
/-- Manuscript exponent with integer subtraction, including negative exponents. -/
theorem prehashCoefficient_eq_zpow (A : ℝ) :
    P.prehashCoefficient A = A * (2 : ℝ) ^ ((m : ℤ) + (r : ℤ) - 2 * (n : ℤ)) := by
  have he : (m : ℤ) + (r : ℤ) - 2 * (n : ℤ) =
      ((m+r : ℕ) : ℤ) - ((2*n : ℕ) : ℤ) := by omega
  rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [zpow_natCast, prehashCoefficient]
  ring

/-- Actual good accepted operator domination. Only m+r_ver bits are charged;
independent verification seed length is absent. -/
theorem goodKernel_domination {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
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
    (softDensity_domination n P.divisible q hs hs0 hσ hσ0 hσ1 hwi hwp A hdom) z c f msg
  convert h using 1
  congr 1
  rw [P.leakedMessage_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat, prehashCoefficient]
  ring

/-- The actual common-kernel error bound in the existing assembled cq trace
norm, exactly equal to the finite-family norm used above. -/
theorem goodKernel_assembled_error_le
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (δ : ℝ) (herr : (∫ xy, ‖real xy - witness xy‖ ∂recordMeasure n) ≤ δ) :
    ‖diagonalAssembly (P.goodKernel.mapDensity real (recordMeasure n)) -
      diagonalAssembly (P.goodKernel.mapDensity witness (recordMeasure n))‖ ≤ δ :=
  (P.goodKernel.mapDensity_assembled_distance_le hr hw hrp hwp).trans herr

/-- Full witness to good pre-hashing output, before privacy amplification.
Every analytic input is the existing explicit full density/YE reference
premise; the output domination and all classical transport are conclusions. -/
theorem fullWitness_prehash {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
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
    (∑ Q, realTrace (P.prehashReference s σ μ Q)) = 1 ∧
    (∀ i, Positive (P.goodKernel.mapDensity witness (recordMeasure n) i)) ∧
    (∑ i, realTrace (P.goodKernel.mapDensity witness (recordMeasure n) i)) ≤ 1 ∧
    (∀ z Q, operator (P.goodKernel.mapDensity witness (recordMeasure n) (z,Q)) ≤
      P.prehashCoefficient A • operator (P.prehashReference s σ μ Q)) ∧
    (∑ i, ‖P.goodKernel.mapDensity real (recordMeasure n) i -
      P.goodKernel.mapDensity witness (recordMeasure n) i‖) ≤ δ := by
  exact ⟨P.prehashReference_positive hs hs0 hσ hσ0 hσ1,
    P.prehashReference_trace hs hs0 hσ hσ0 hσ1,
    P.goodKernel.mapDensity_positive hw hwp,
    (P.goodKernel.mapDensity_trace_le hw hwp).trans hwm,
    P.goodKernel_domination hs hs0 hσ hσ0 hσ1 hw hwp A hdom,
    P.goodKernel_error_le real witness hr hw hrp hwp δ herr⟩

end ReconciliationProtocol
end CVQKD.Parallel.Reconciliation

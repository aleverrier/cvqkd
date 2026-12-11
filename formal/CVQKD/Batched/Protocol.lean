import CVQKD.HolevoScore.Kernel.Properties

/-! The v0.25 classical map. Bob's complete batch precedes Alice's fixed
decoder. All rejections after that batch have one public form. The reused
`KernelProtocol` contains fixed protocol data, not the old message schedule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

/-- Precisely Bob's four public fields, in the order of Appendix A.3.
The soft information itself contains neither syndrome nor verification. -/
abbrev Batch (_P : KernelProtocol n m r q V) :=
  Announcement n q × Syndrome m × V × VerificationTag r

def batch (z : RawTargets n) (v : V) (xy : Records n) : Batch P :=
  (announce n P.divisible q z xy.2, P.syndrome z, v, P.verification v z)

omit [MeasurableSingletonClass V] in
theorem measurable_batch (z : RawTargets n) (v : V) : Measurable (batch P z v) :=
  ((measurable_announce n P.divisible q z).comp measurable_snd).prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_const))

/-- Only X, the soft information, and the syndrome enter the fixed decoder. -/
def candidate (X : Outcome n) (Q : Batch P) : Option (RawTargets n) :=
  P.decoder X Q.1 Q.2.1

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem candidate_batch (z : RawTargets n) (v : V) (xy : Records n) :
    candidate P xy.1 (batch P z v xy) = P.guess z xy := rfl

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem candidate_verification_independent (X : Outcome n)
    (c : Announcement n q) (s : Syndrome m) (v v' : V)
    (tag tag' : VerificationTag r) :
    candidate P X (c,s,v,tag) = candidate P X (c,s,v',tag') := rfl

/-- Initial abort, or the entire batch followed by an undifferentiated reject.
The sum constructor is the rejection symbol; there is no private reason field. -/
abbrev AbortTranscript := Unit ⊕ Batch P

local instance sumSingleton {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    MeasurableSingletonClass (A ⊕ B) where
  measurableSet_singleton x := by
    cases x with
    | inl a => simpa only [Set.image_singleton] using
        (measurableSet_singleton a).inl_image (β := B)
    | inr b => simpa only [Set.image_singleton] using
        (measurableSet_singleton b).inr_image (α := A)

instance abortTranscriptSingleton : MeasurableSingletonClass (AbortTranscript P) := by
  dsimp [AbortTranscript, Batch]
  infer_instance

def abortOutput (z : RawTargets n) (v : V) (xy : Records n) : AbortTranscript P :=
  if P.bobAccept xy.2 then Sum.inr (batch P z v xy) else Sum.inl ()

omit [MeasurableSingletonClass V] in
theorem measurable_abortOutput (z : RawTargets n) (v : V) :
    Measurable (abortOutput P z v) :=
  Measurable.ite (P.measurableSet_bobAccept.preimage measurable_snd)
    (measurable_inr.comp (measurable_batch P z v)) measurable_const

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem abortOutput_bob_iff (z : RawTargets n) (v : V) (xy : Records n) :
    abortOutput P z v xy = Sum.inl () ↔ ¬ P.bobAccept xy.2 := by
  by_cases hb : P.bobAccept xy.2 <;> simp [abortOutput, hb]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem abortOutput_reject_iff (z : RawTargets n) (v : V) (xy : Records n)
    (Q : Batch P) :
    abortOutput P z v xy = Sum.inr Q ↔ P.bobAccept xy.2 ∧ batch P z v xy = Q := by
  by_cases hb : P.bobAccept xy.2 <;> simp [abortOutput, hb]

/-- The accepted private target and the actual batch. Acceptance is encoded by
the accepted branch of the complete output, so it needs no constant register. -/
def output (z : RawTargets n) (v : V) (xy : Records n) : RawTargets n × Batch P :=
  (z, batch P z v xy)

omit [MeasurableSingletonClass V] in
theorem measurable_output (z : RawTargets n) (v : V) : Measurable (output P z v) :=
  measurable_const.prodMk (measurable_batch P z v)

def acceptedKernel : FiniteClassicalKernel (Records n) (RawTargets n × Batch P) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => output P a.1 a.2)
    (fun a => measurable_output P a.1 a.2)
    (fun a => {xy | P.accepted a.1 a.2 xy}) (fun a => P.measurableSet_accepted a.1 a.2)

/-- New abort blocks are constructed on the original records. In particular,
they are not obtained by postprocessing the earlier decoder-failure output. -/
def abortKernel : FiniteClassicalKernel (Records n) (AbortTranscript P) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => abortOutput P a.1 a.2)
    (fun a => measurable_abortOutput P a.1 a.2)
    (fun a => {xy | P.accepted a.1 a.2 xy}ᶜ)
    (fun a => (P.measurableSet_accepted a.1 a.2).compl)

theorem abortKernel_bob_weight (xy : Records n) :
    (abortKernel P).weight (Sum.inl ()) xy = if P.bobAccept xy.2 then 0 else 1 := by
  simp only [abortKernel, randomizedSelectionKernel, Set.mem_compl_iff,
    Set.mem_ofPred_eq, abortOutput_bob_iff]
  by_cases hb : P.bobAccept xy.2
  · simp [hb]
  · have ha (a : RawTargets n × V) : ¬ P.accepted a.1 a.2 xy := fun h => hb h.1
    simp only [hb, ha, not_false_eq_true, and_self, ite_true]
    exact P.jointSeedProbability_sum

theorem accepted_abort_total_weight (xy : Records n) :
    (∑ i, (acceptedKernel P).weight i xy) + (∑ j, (abortKernel P).weight j xy) = 1 := by
  simp only [acceptedKernel, abortKernel, randomizedSelectionKernel_total_weight,
    Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [← Finset.sum_add_distrib]
  have he (a : RawTargets n × V) :
      (if P.accepted a.1 a.2 xy then P.jointSeedProbability a else 0) +
      (if ¬ P.accepted a.1 a.2 xy then P.jointSeedProbability a else 0) =
        P.jointSeedProbability a := by
    by_cases ha : P.accepted a.1 a.2 xy <;> simp [ha]
  simp only [he]
  exact P.jointSeedProbability_sum

/-- Exact relabelling of accepted transcripts only: remove constant ready and
accept fields and reorder the batch. This is not a map of abort transcripts. -/
def transcriptEquiv : Batch P ≃ P.PublicTranscript where
  toFun Q := (Q.1, Q.2.2.1, Q.2.1, Q.2.2.2, (), ())
  invFun Q := (Q.1, Q.2.2.1, Q.2.1, Q.2.2.2.1)
  left_inv _ := rfl
  right_inv Q := by
    rcases Q with ⟨c,v,s,t,a,b⟩
    cases a
    cases b
    rfl

def rawTranscriptEquiv : (RawTargets n × Batch P) ≃ (RawTargets n × P.PublicTranscript) :=
  Equiv.prodCongr (Equiv.refl _) (transcriptEquiv P)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem output_relabel (z : RawTargets n) (v : V) (xy : Records n) :
    rawTranscriptEquiv P (output P z v xy) = P.output z v xy := rfl

theorem acceptedKernel_weight_relabel (i : RawTargets n × Batch P) (xy : Records n) :
    (acceptedKernel P).weight i xy = P.acceptedKernel.weight (rawTranscriptEquiv P i) xy := by
  simp only [acceptedKernel, KernelProtocol.acceptedKernel, randomizedSelectionKernel,
    Set.mem_ofPred_eq]
  apply Finset.sum_congr rfl
  intro a _
  have he : P.output a.1 a.2 xy = rawTranscriptEquiv P i ↔ output P a.1 a.2 xy = i := by
    rw [← output_relabel]
    exact (rawTranscriptEquiv P).injective.eq_iff
  rw [he]

theorem acceptedKernel_guess_none (i : RawTargets n × Batch P) (xy : Records n)
    (hnone : P.guess i.1 xy = none) : (acceptedKernel P).weight i xy = 0 := by
  rw [acceptedKernel_weight_relabel]
  exact P.acceptedKernel_guess_none (rawTranscriptEquiv P i) xy hnone

/-- Alice's actual candidate is retained privately until hashing. Neither this
candidate nor the analytical good/bad event is a public output register. -/
def decodedKernel : FiniteClassicalKernel (Records n)
    (RawTargets n × (RawTargets n × Batch P)) :=
  (acceptedKernel P).refineSome (fun i => P.guess i.1) (fun i => P.measurable_guess i.1)

theorem decodedKernel_weight_relabel (a z : RawTargets n) (Q : Batch P) (xy : Records n) :
    (decodedKernel P).weight (a,(z,Q)) xy =
      P.decodedKernel.weight (a,(z,transcriptEquiv P Q)) xy := by
  simp only [decodedKernel, KernelProtocol.decodedKernel, FiniteClassicalKernel.refineSome]
  rw [acceptedKernel_weight_relabel]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

omit [CompleteSpace E] [SeparableSpace E] in
theorem acceptedKernel_mapDensity_relabel (w : Records n → HermitianTC E)
    (i : RawTargets n × Batch P) :
    (acceptedKernel P).mapDensity w (recordMeasure n) i =
      P.acceptedKernel.mapDensity w (recordMeasure n) (rawTranscriptEquiv P i) := by
  unfold FiniteClassicalKernel.mapDensity
  congr 1
  funext xy
  simp only [selectedDensity, acceptedKernel_weight_relabel]

omit [CompleteSpace E] [SeparableSpace E] in
/-- Equality of the full accepted Eve operators, with both raw strings,
for every input density. No Gaussian or independence premise on that density. -/
theorem decodedKernel_mapDensity_relabel (w : Records n → HermitianTC E)
    (a z : RawTargets n) (Q : Batch P) :
    (decodedKernel P).mapDensity w (recordMeasure n) (a,(z,Q)) =
      P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,transcriptEquiv P Q)) := by
  unfold FiniteClassicalKernel.mapDensity
  congr 1
  funext xy
  simp only [selectedDensity, decodedKernel_weight_relabel]

end CVQKD.Batched

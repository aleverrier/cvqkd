import CVQKD.Batched.Output
import CVQKD.HolevoScore.Kernel.Adapter

/-! Operational branch regressions for Appendix A.3. `execute` reads only the
fixed decoder and the actual records. Its acceptance and decoded labels are
proved to be those used by the operator-valued output construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
open MeasureTheory CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation
namespace CVQKD.Batched
open CVQKD.HolevoScore

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  (P : KernelProtocol n m r q V) {F K : Type*}

def aliceAccept (X : Outcome n) (Q : Batch P) : Prop :=
  ∃ d, candidate P X Q = some d ∧ P.verification Q.2.2.1 d = Q.2.2.2 ∧
    P.certifiedAccept X Q.1 d

theorem accepted_iff_batched_decision (z : RawTargets n) (v : V) (xy : Records n) :
    P.accepted z v xy ↔ P.bobAccept xy.2 ∧ aliceAccept P xy.1 (batch P z v xy) := Iff.rfl

/-- The literal complete output for fixed random choices. Abort branches
forget every PA seed and both keys. Sampling these latent variables in advance
is harmless because the kernel sums them out on branches that do not send them. -/
def execute (hash : F → RawTargets n → K) (z : RawTargets n) (v : V) (f : F)
    (xy : Records n) : KeyOutputLabel P F K :=
  if P.bobAccept xy.2 then
    match candidate P xy.1 (batch P z v xy) with
    | none => .inl (.inr (batch P z v xy))
    | some d =>
        if P.verification v d = P.verification v z ∧
            P.certifiedAccept xy.1 (batch P z v xy).1 d then
          .inr ((f,(hash f d, hash f z)),batch P z v xy)
        else .inl (.inr (batch P z v xy))
  else .inl (.inl ())

theorem execute_initial_abort (hash : F → RawTargets n → K)
    (z : RawTargets n) (v : V) (f : F) (xy : Records n) (hb : ¬ P.bobAccept xy.2) :
    execute P hash z v f xy = .inl (.inl ()) := by simp [execute, hb]

theorem execute_decoder_failure (hash : F → RawTargets n → K)
    (z : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : P.bobAccept xy.2) (hd : P.guess z xy = none) :
    execute P hash z v f xy = .inl (.inr (batch P z v xy)) := by
  simp [execute, hb, candidate_batch, hd]

theorem execute_verification_mismatch (hash : F → RawTargets n → K)
    (z d : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : P.bobAccept xy.2) (hd : P.guess z xy = some d)
    (hv : P.verification v d ≠ P.verification v z) :
    execute P hash z v f xy = .inl (.inr (batch P z v xy)) := by
  simp [execute, hb, candidate_batch, hd, hv]

theorem execute_statistical_rejection (hash : F → RawTargets n → K)
    (z d : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : P.bobAccept xy.2) (hd : P.guess z xy = some d)
    (hs : ¬ P.certifiedAccept xy.1 (batch P z v xy).1 d) :
    execute P hash z v f xy = .inl (.inr (batch P z v xy)) := by
  simp [execute, hb, candidate_batch, hd, hs]

/-- Both correct and wrong-string collisions use the actual decoded word. -/
theorem execute_acceptance (hash : F → RawTargets n → K)
    (z d : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : P.bobAccept xy.2) (hd : P.guess z xy = some d)
    (hv : P.verification v d = P.verification v z)
    (hs : P.certifiedAccept xy.1 (batch P z v xy).1 d) :
    execute P hash z v f xy = .inr ((f,(hash f d,hash f z)),batch P z v xy) := by
  simp [execute, hb, candidate_batch, hd, hv, hs]

theorem execute_correct_acceptance (hash : F → RawTargets n → K)
    (z : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : P.bobAccept xy.2) (hd : P.guess z xy = some z)
    (hs : P.certifiedAccept xy.1 (batch P z v xy).1 z) :
    execute P hash z v f xy = .inr ((f,(hash f z,hash f z)),batch P z v xy) :=
  execute_acceptance P hash z z v f xy hb hd rfl hs

/-- This regression deliberately retains an incorrect candidate whenever the
actual hash collision and statistical tests permit it; correctness is a bound. -/
theorem execute_wrong_collision (hash : F → RawTargets n → K)
    (z d : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : P.bobAccept xy.2) (hd : P.guess z xy = some d) (hne : d ≠ z)
    (hv : P.verification v d = P.verification v z)
    (hs : P.certifiedAccept xy.1 (batch P z v xy).1 d) :
    execute P hash z v f xy = .inr ((f,(hash f d,hash f z)),batch P z v xy) ∧
    P.guess z xy ≠ some z :=
  ⟨execute_acceptance P hash z d v f xy hb hd hv hs,
    by simpa only [hd, ne_eq, Option.some.injEq] using hne⟩

theorem execute_accept_iff (hash : F → RawTargets n → K)
    (z : RawTargets n) (v : V) (f : F) (xy : Records n) :
    outputAcceptFlag P (execute P hash z v f xy) = true ↔ P.accepted z v xy := by
  by_cases hb : P.bobAccept xy.2
  · cases hd : P.guess z xy with
    | none => simp [execute, hb, candidate_batch, hd, outputAcceptFlag, KernelProtocol.accepted]
    | some d =>
        simp only [execute, if_pos hb, candidate_batch, hd]
        by_cases hs : P.verification v d = P.verification v z ∧
            P.certifiedAccept xy.1 (batch P z v xy).1 d
        · rw [if_pos hs]
          exact ⟨fun _ => ⟨hb,d,hd,hs.1,hs.2⟩, fun _ => rfl⟩
        · rw [if_neg hs]
          constructor
          · intro h
            cases h
          · rintro ⟨_,d',hd',hv,hstat⟩
            have he : d' = d := Option.some.inj (hd'.symm.trans hd)
            subst d'
            exact False.elim (hs ⟨hv,hstat⟩)
  · simp [execute, hb, outputAcceptFlag, KernelProtocol.accepted]

theorem execute_reject (hash : F → RawTargets n → K)
    (z : RawTargets n) (v : V) (f : F) (xy : Records n) (ha : ¬ P.accepted z v xy) :
    execute P hash z v f xy = .inl (abortOutput P z v xy) := by
  by_cases hb : P.bobAccept xy.2
  · cases hd : P.guess z xy with
    | none => simp [execute, hb, candidate_batch, hd, abortOutput]
    | some d =>
        have hs : ¬ (P.verification v d = P.verification v z ∧
            P.certifiedAccept xy.1 (batch P z v xy).1 d) :=
          fun h => ha ⟨hb,d,hd,h.1,h.2⟩
        simp [execute, hb, candidate_batch, hd, hs, abortOutput]
  · simp [execute, hb, abortOutput]

theorem abort_has_no_keys_or_seed (a : AbortTranscript P) :
    outputAliceKey P (.inl a : KeyOutputLabel P F K) = none ∧
    outputBobKey P (.inl a : KeyOutputLabel P F K) = none ∧
    outputPASeed P (.inl a : KeyOutputLabel P F K) = none := ⟨rfl,rfl,rfl⟩

theorem rejection_public_transcript (Q : Batch P) :
    publicTranscript P (.inl (.inr Q) : KeyOutputLabel P F K) = .inr (Q,none) := rfl

theorem acceptance_public_transcript (Q : Batch P) (f : F) (a b : K) :
    publicTranscript P (.inr ((f,(a,b)),Q)) = .inr (Q,some f) := rfl

/-- Two tag values can change verification without changing the candidate.
This is conditional only on the actual proposed d and two distinct tags. -/
theorem verification_can_change_without_candidate (X : Outcome n) (M : Announcement n q)
    (s : Syndrome m) (v : V) (d : RawTargets n) (tag : VerificationTag r)
    (hd : P.decoder X M s = some d) (htag : tag ≠ P.verification v d) :
    candidate P X (M,s,v,P.verification v d) = some d ∧
    candidate P X (M,s,v,tag) = some d ∧
    P.verification v d = ((M,s,v,P.verification v d) : Batch P).2.2.2 ∧
    P.verification v d ≠ ((M,s,v,tag) : Batch P).2.2.2 :=
  ⟨hd,hd,rfl,Ne.symm htag⟩

section KernelLink
variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem acceptedKernel_execution (hash : F → RawTargets n → K) (f : F)
    (i : RawTargets n × Batch P) (xy : Records n) :
    (acceptedKernel P).weight i xy = ∑ a : RawTargets n × V,
      if outputAcceptFlag P (execute P hash a.1 a.2 f xy) = true ∧ output P a.1 a.2 xy = i
      then P.jointSeedProbability a else 0 := by
  simp only [acceptedKernel, randomizedSelectionKernel, Set.mem_ofPred_eq, execute_accept_iff]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> rfl

theorem abortKernel_execution (hash : F → RawTargets n → K) (f : F)
    (a : AbortTranscript P) (xy : Records n) :
    (abortKernel P).weight a xy = ∑ zv : RawTargets n × V,
      if execute P hash zv.1 zv.2 f xy = .inl a then P.jointSeedProbability zv else 0 := by
  simp only [abortKernel, randomizedSelectionKernel, Set.mem_compl_iff, Set.mem_ofPred_eq]
  apply Finset.sum_congr rfl
  intro zv _
  have he : (¬ P.accepted zv.1 zv.2 xy ∧ abortOutput P zv.1 zv.2 xy = a) ↔
      execute P hash zv.1 zv.2 f xy = .inl a := by
    constructor
    · rintro ⟨ha,hr⟩
      rw [execute_reject P hash _ _ _ _ ha, hr]
    · intro h
      have ha : ¬ P.accepted zv.1 zv.2 xy := by
        intro ha
        have hf := (execute_accept_iff P hash zv.1 zv.2 f xy).mpr ha
        rw [h] at hf
        cases hf
      exact ⟨ha, Sum.inl.inj ((execute_reject P hash _ _ _ _ ha).symm.trans h)⟩
  simp only [he]

/-- The candidate refined into the accepted operator kernel is exactly D. -/
theorem decodedKernel_actual_candidate (d z : RawTargets n) (Q : Batch P) (xy : Records n) :
    (decodedKernel P).weight (d,(z,Q)) xy =
      if P.guess z xy = some d then (acceptedKernel P).weight (z,Q) xy else 0 := rfl

end KernelLink

section PhysicalRejections
variable (S : Protocol n m r q V)

theorem execute_alice_energy_rejection (hash : F → RawTargets n → K)
    (z d : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : S.bobAccept xy.2) (hd : S.guess z xy = some d)
    (he : S.A < ‖xy.1‖^2 / n) :
    execute S.toKernel hash z v f xy = .inl (.inr (batch S.toKernel z v xy)) :=
  execute_statistical_rejection S.toKernel hash z d v f xy hb hd (fun h => not_le_of_gt he h.1)

theorem execute_upper_score_rejection (hash : F → RawTargets n → K)
    (z d : RawTargets n) (v : V) (f : F) (xy : Records n)
    (hb : S.bobAccept xy.2) (hd : S.guess z xy = some d)
    (he : S.tau < S.upperScore xy.1 (batch S.toKernel z v xy).1 d) :
    execute S.toKernel hash z v f xy = .inl (.inr (batch S.toKernel z v xy)) :=
  execute_statistical_rejection S.toKernel hash z d v f xy hb hd (fun h => not_le_of_gt he h.2)

end PhysicalRejections
end CVQKD.Batched

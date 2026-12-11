import CVQKD.Batched.Semantics
import CVQKD.Batched.Weights
import CVQKD.Batched.Native

/-! Complete operational semantics for the v0.35 batched message protocol.
The execution distribution is identified with the existing operator output,
and the complete public transcript/Eve marginal is preserved by idealisation.
Neither accepted states nor their public marginals are normalised. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {F K : Type*} [Fintype F] [Fintype K] [DecidableEq K]

/-- Independent private target, verification seed and PA seed, pushed through
literal execution. The PA seed is summed out on both abort forms. -/
def executionWeight (p : F → ℝ) (hash : F → RawTargets n → K)
    (i : KeyOutputLabel P F K) (xy : Records n) : ℝ :=
  ∑ zv : RawTargets n × V, ∑ f : F,
    if execute P hash zv.1 zv.2 f xy = i then P.jointSeedProbability zv * p f else 0

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype F] [Fintype K] [DecidableEq K] in
/-- Every accepted execution retains the actual decoded word and both hashes. -/
theorem execute_eq_accepted_iff (hash : F → RawTargets n → K)
    (z : RawTargets n) (v : V) (f : F) (xy : Records n)
    (j : AcceptedKeyLabel P F K) :
    execute P hash z v f xy = .inr j ↔
      P.accepted z v xy ∧ f = j.1.1 ∧ batch P z v xy = j.2 ∧
        ∃ d, P.guess z xy = some d ∧ (hash f d, hash f z) = j.1.2 := by
  rcases j with ⟨⟨f',a,b⟩,Q⟩
  by_cases hb : P.bobAccept xy.2
  · cases hd : P.guess z xy with
    | none => simp [execute, hb, candidate_batch, hd, KernelProtocol.accepted]
    | some d =>
      by_cases hs : P.verification v d = P.verification v z ∧
          P.certifiedAccept xy.1 (batch P z v xy).1 d
      · have ha : P.accepted z v xy := ⟨hb,d,hd,hs.1,hs.2⟩
        simp only [execute, if_pos hb, candidate_batch, hd, if_pos hs,
          Sum.inr.injEq, Prod.mk.injEq, ha, true_and, Option.some.injEq]
        constructor
        · rintro ⟨⟨hf,hh⟩,hQ⟩
          exact ⟨hf,hQ,d,rfl,hh⟩
        · rintro ⟨hf,hQ,d',hd',hh⟩
          subst d'
          exact ⟨⟨hf,hh⟩,hQ⟩
      · have ha : ¬ P.accepted z v xy := by
          rintro ⟨_,d',hd',hv,hstat⟩
          have he : d' = d := Option.some.inj (hd'.symm.trans hd)
          subst d'
          exact hs ⟨hv,hstat⟩
        simp [execute, hb, candidate_batch, hd, hs, ha]
  · have ha : ¬ P.accepted z v xy := fun h => hb h.1
    simp [execute, hb, ha]

/-- Accepted output labels determine the verification seed that was sent. -/
theorem acceptedKernel_weight_explicit (z : RawTargets n) (Q : Batch P) (xy : Records n) :
    (acceptedKernel P).weight (z,Q) xy =
      if P.accepted z Q.2.2.1 xy ∧ batch P z Q.2.2.1 xy = Q
        then P.jointSeedProbability (z,Q.2.2.1) else 0 := by
  simp only [acceptedKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (z,Q.2.2.1)]
  · simp only [output, Prod.mk.injEq, true_and]
  · intro zv _ hne
    apply if_neg
    rintro ⟨_,he⟩
    apply hne
    apply Prod.ext
    · exact congrArg (fun o : RawTargets n × Batch P => o.1) he
    · exact congrArg (fun o : RawTargets n × Batch P => o.2.2.2.1) he
  · simp

omit [Fintype K] in
/-- Exact equality between the literal independent-randomness program and
its accepted scalar kernel, retaining both actual final keys. -/
theorem executionWeight_accepted (p : F → ℝ) (hash : F → RawTargets n → K)
    (j : AcceptedKeyLabel P F K) (xy : Records n) :
    executionWeight P p hash (.inr j) xy = acceptedKeyWeight P p hash j xy := by
  unfold executionWeight acceptedKeyWeight
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single j.2.2.2.1]
  · rw [Finset.sum_eq_single j.1.1]
    · simp only [decodedKernel, FiniteClassicalKernel.refineSome,
        acceptedKernel_weight_explicit]
      cases hd : P.guess z xy with
      | none =>
        have ha : ¬ P.accepted z j.2.2.2.1 xy := by
          rintro ⟨_,d,h,_,_⟩
          rw [hd] at h
          cases h
        simp [execute_eq_accepted_iff, ha, hd]
      | some d =>
        simp only [Option.some.injEq]
        rw [Finset.sum_eq_single d]
        · simp only [ite_true]
          by_cases ha : P.accepted z j.2.2.2.1 xy ∧ batch P z j.2.2.2.1 xy = j.2
          · simp [execute_eq_accepted_iff, hd, ha.1, ha.2, mul_comm]
          · simp [execute_eq_accepted_iff, hd, ha, mul_comm]
            exact fun hac hbatch _ => False.elim (ha ⟨hac,hbatch⟩)
        · intro d' _ hne
          simp [Ne.symm hne]
        · simp
    · intro f _ hf
      apply if_neg
      intro he
      exact hf ((execute_eq_accepted_iff P hash z j.2.2.2.1 f xy j).mp he).2.1
    · simp
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro f _
    apply if_neg
    intro he
    have hb := ((execute_eq_accepted_iff P hash z v f xy j).mp he).2.2.1
    exact hv (congrArg (fun Q : Batch P => Q.2.2.1) hb)
  · simp

omit [Fintype K] in
/-- The independent PA randomness is absent from both complete abort forms. -/
theorem executionWeight_abort (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (a : AbortTranscript P) (xy : Records n) :
    executionWeight P p hash (.inl a) xy = (abortKernel P).weight a xy := by
  obtain ⟨f₀⟩ : Nonempty F := by
    by_contra hn
    have : IsEmpty F := not_nonempty_iff.mp hn
    have hz : (∑ f : F, p f) = 0 := Finset.sum_eq_zero (fun f _ => isEmptyElim f)
    linarith [hp.2]
  rw [abortKernel_execution P hash f₀]
  unfold executionWeight
  apply Finset.sum_congr rfl
  intro zv _
  have he (f : F) : execute P hash zv.1 zv.2 f xy = .inl a ↔
      execute P hash zv.1 zv.2 f₀ xy = .inl a := by
    by_cases ha : P.accepted zv.1 zv.2 xy
    · have hnot (g : F) : execute P hash zv.1 zv.2 g xy ≠ .inl a := by
        intro h
        have hf := (execute_accept_iff P hash zv.1 zv.2 g xy).mpr ha
        rw [h] at hf
        cases hf
      simp [hnot]
    · rw [execute_reject P hash _ _ _ _ ha, execute_reject P hash _ _ _ _ ha]
  simp only [he]
  by_cases h : execute P hash zv.1 zv.2 f₀ xy = .inl a
  · simp [h, ← Finset.mul_sum, hp.2]
  · simp [h]

omit [Fintype K] in
/-- The entire operational program, including both abort forms, is exactly
represented by the complete scalar output weights. -/
theorem executionWeight_eq_actualOutputWeight (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (i : KeyOutputLabel P F K) (xy : Records n) :
    executionWeight P p hash i xy = actualOutputWeight P p hash i xy := by
  cases i with
  | inl a => exact executionWeight_abort P p hp hash a xy
  | inr j => exact executionWeight_accepted P p hash j xy

/-- The literal program exhausts all outputs for each continuous input.
The three random choices retain their actual independent probability laws. -/
theorem executionWeight_total (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (xy : Records n) :
    (∑ i : KeyOutputLabel P F K, executionWeight P p hash i xy) = 1 := by
  unfold executionWeight
  rw [Finset.sum_comm]
  have he (zv : RawTargets n × V) :
      (∑ i : KeyOutputLabel P F K, ∑ f : F,
        if execute P hash zv.1 zv.2 f xy = i then P.jointSeedProbability zv * p f else 0) =
        ∑ f : F, P.jointSeedProbability zv * p f := by
    rw [Finset.sum_comm]
    simp
  simp_rw [he, ← Finset.mul_sum, hp.2, mul_one]
  exact P.jointSeedProbability_sum

/-- A full measurable classical channel built from the literal execution
program; its total mass is exactly one, including every abort. -/
def executionKernel (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) : FiniteClassicalKernel (Records n) (KeyOutputLabel P F K) where
  weight := executionWeight P p hash
  measurable i := by
    have he : executionWeight P p hash i = actualOutputWeight P p hash i :=
      funext (executionWeight_eq_actualOutputWeight P p hp hash i)
    rw [he]
    exact actualOutputWeight_measurable P p hash i
  nonneg i xy := by
    rw [executionWeight_eq_actualOutputWeight P p hp hash i xy]
    exact actualOutputWeight_nonneg P p hp.1 hash i xy
  total_le_one xy := (executionWeight_total P p hp hash xy).le

/-- The retained classical index includes exactly the complete public messages:
initial abort, full batch and rejection, or full batch and acceptance/PA seed. -/
abbrev CompletePublicLabel (F : Type*) := Unit ⊕ (Batch P × Option F)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- Each actual quantum output block is the Eve-valued integral of the
literal protocol execution probability on continuous records. -/
theorem actualFlaggedKeyState_eq_executionKernel (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hw : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    actualFlaggedKeyState P p hash w =
      diagonalAssembly ((executionKernel P p hp hash).mapDensity w (recordMeasure n)) := by
  unfold actualFlaggedKeyState withAbort
  apply congrArg diagonalAssembly
  funext i
  have h := actualOutputWeight_integral P p hp.1 hash hi hw i
  simp only [actualFlaggedKeyState, withAbort, diagonalBlock_diagonalAssembly] at h
  rw [h]
  unfold FiniteClassicalKernel.mapDensity
  congr 1
  funext xy
  simp only [selectedDensity, executionKernel, executionWeight_eq_actualOutputWeight P p hp]

/-- The literal native PM implementation is the full execution kernel applied
to the Gaussian-modulation channel density, including both keys and all aborts. -/
theorem nativeActualFlaggedState_eq_executionKernel
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    nativeActualFlaggedState P sourceParameter attack p hash =
      diagonalAssembly ((CVQKD.Channels.nativeKernel sourceParameter (executionKernel P p hp hash)).mapDensity
        (CVQKD.Channels.mixedModulationDensity n sourceParameter attack) (recordMeasure n)) := by
  rw [CVQKD.SecondSimplification.nativeKernel_output_direct, nativeActualFlaggedState_eq]
  apply actualFlaggedKeyState_eq_executionKernel P p hp hash
  · exact CVQKD.SecondSimplification.mixedPMDensity_integrable_traceLimit n sourceParameter attack
  · exact Eventually.of_forall (CVQKD.Channels.mixedPMDensity_positive n sourceParameter attack)

/-- The actual public transcript/Eve block obtained by discarding both keys.
This keeps every abort block separately and includes the actual PA seed. -/
def completePublicBlock (ρ : HermitianTC (Blocks (KeyOutputLabel P F K) E)) :
    CompletePublicLabel P F → HermitianTC E
  | .inl _ => diagonalBlock (.inl (.inl ())) ρ
  | .inr (Q,none) => diagonalBlock (.inl (.inr Q)) ρ
  | .inr (Q,some f) => ∑ ab : K × K, diagonalBlock (.inr ((f,ab),Q)) ρ

omit [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq K] [SeparableSpace E] in
/-- This marginal is exactly the pushforward by the independently defined
public-transcript accessor of the literal complete output label. -/
theorem completePublicBlock_eq_pushforward
    (ρ : HermitianTC (Blocks (KeyOutputLabel P F K) E)) (Q : CompletePublicLabel P F) :
    completePublicBlock P ρ Q =
      ∑ i : KeyOutputLabel P F K,
        if publicTranscript P i = Q then diagonalBlock i ρ else 0 := by
  cases Q with
  | inl u =>
    cases u
    simp [completePublicBlock, publicTranscript, Fintype.sum_sum_type]
  | inr Q =>
    rcases Q with ⟨Q,_ | f⟩
    · simp only [completePublicBlock, Fintype.sum_sum_type, publicTranscript,
        Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
        Option.some_ne_none, and_false, ite_false,
        Finset.sum_const_zero, zero_add, add_zero, and_true]
      rw [Finset.sum_eq_single Q]
      · simp
      · intro Q' _ hne
        simp [hne]
      · simp
    · simp only [completePublicBlock, Fintype.sum_sum_type, publicTranscript,
        Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
        Option.some.injEq, and_false, ite_false,
        Finset.sum_const_zero, zero_add, add_zero]
      rw [Fintype.sum_prod_type (f := fun j : AcceptedKeyLabel P F K =>
        if j.2 = Q ∧ j.1.1 = f then diagonalBlock (.inr j) ρ else 0)]
      have he (fk : F × (K × K)) :
          (∑ Q' : Batch P, if Q' = Q ∧ fk.1 = f then
            diagonalBlock (.inr (fk,Q')) ρ else 0) =
          if fk.1 = f then diagonalBlock (.inr (fk,Q)) ρ else 0 := by
        rw [Finset.sum_eq_single Q]
        · simp
        · intro Q' _ hne
          simp [hne]
        · simp
      simp_rw [he]
      rw [Fintype.sum_prod_type (f := fun fk : F × (K × K) =>
        if fk.1 = f then diagonalBlock (.inr (fk,Q)) ρ else 0)]
      rw [Finset.sum_eq_single f]
      · simp
      · intro f' _ hne
        simp [hne]
      · simp

def completePublicMarginal (ρ : HermitianTC (Blocks (KeyOutputLabel P F K) E)) :
    HermitianTC (Blocks (CompletePublicLabel P F) E) :=
  diagonalAssembly (completePublicBlock P ρ)

omit [Fintype F] [SeparableSpace E] in
/-- Summing the correlated uniform pair leaves the exact original Eve operator.
This is an operator identity, stronger than equality of transcript probabilities. -/
theorem idealKeyBlocks_sum [Nonempty K] (p : F → ℝ)
    (hash : F → RawTargets n → K) (w : Records n → HermitianTC E)
    (f : F) (Q : Batch P) :
    (∑ ab : K × K, idealKeyBlocks P p hash w ((f,ab),Q)) =
      ∑ ab : K × K, actualKeyBlocks P p hash w ((f,ab),Q) := by
  rw [Fintype.sum_prod_type]
  simp_rw [idealKeyBlocks_actual_retained]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

omit [SeparableSpace E] in
/-- Complete idealisation preserves the actual public transcript and Eve on
both acceptance and every abort branch, with no trace normalisation. -/
theorem completePublicMarginal_ideal_eq_actual [Nonempty K] (p : F → ℝ)
    (hash : F → RawTargets n → K) (w : Records n → HermitianTC E) :
    completePublicMarginal P (idealFlaggedKeyState P p hash w) =
      completePublicMarginal P (actualFlaggedKeyState P p hash w) := by
  apply congrArg diagonalAssembly
  funext Q
  cases Q with
  | inl u =>
      simp [completePublicBlock, idealFlaggedKeyState, actualFlaggedKeyState, withAbort]
  | inr Q =>
    rcases Q with ⟨Q,_ | f⟩
    · simp [completePublicBlock, idealFlaggedKeyState, actualFlaggedKeyState, withAbort]
    · simp only [completePublicBlock, idealFlaggedKeyState, actualFlaggedKeyState,
        withAbort, diagonalBlock_diagonalAssembly, Sum.elim_inr]
      exact idealKeyBlocks_sum P p hash w f Q

omit [SeparableSpace E] in
/-- Native Gaussian-modulation outputs preserve the same full public/Eve
marginal. Source replacement acts on the complete operator output. -/
theorem native_completePublicMarginal_ideal_eq_actual [Nonempty K]
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    completePublicMarginal P (nativeIdealFlaggedState P sourceParameter attack p hash) =
      completePublicMarginal P (nativeActualFlaggedState P sourceParameter attack p hash) := by
  rw [nativeIdealFlaggedState_eq, nativeActualFlaggedState_eq]
  exact completePublicMarginal_ideal_eq_actual P p hash _

end CVQKD.Batched

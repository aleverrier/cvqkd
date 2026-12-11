import CVQKD.Batched.Protocol

/-! Both actual final keys, the v0.25 transcripts, and arbitrary Eve.
Accepted operator states transport exactly; the newly constructed abort blocks
cancel only against the new ideal output. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

abbrev AcceptedKeyLabel (F K : Type*) := (F × (K × K)) × Batch P
abbrev KeyOutputLabel (F K : Type*) := AbortTranscript P ⊕ AcceptedKeyLabel P F K

def keyEquiv (F K : Type*) : AcceptedKeyLabel P F K ≃ P.AcceptedKeyLabel F K :=
  Equiv.prodCongr (Equiv.refl _) (transcriptEquiv P)

def outputAcceptFlag : KeyOutputLabel P F K → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

def outputAliceKey : KeyOutputLabel P F K → Option K :=
  Sum.elim (fun _ => none) (fun j => some j.1.2.1)

def outputBobKey : KeyOutputLabel P F K → Option K :=
  Sum.elim (fun _ => none) (fun j => some j.1.2.2)

def outputPASeed : KeyOutputLabel P F K → Option F :=
  Sum.elim (fun _ => none) (fun j => some j.1.1)

/-- `inl ()` is initial abort; `(Q,none)` is batch/reject; `(Q,some f)` is
batch/accept/f. Neither raw string, key nor rejection reason is public here. -/
def publicTranscript : KeyOutputLabel P F K → Unit ⊕ (Batch P × Option F)
  | .inl (.inl _) => .inl ()
  | .inl (.inr Q) => .inr (Q,none)
  | .inr j => .inr (j.2,some j.1.1)

/-- Hash Alice's actual decoded word and Bob's fresh target with the same
independent PA seed. The seed law is arbitrary finite and normalised. -/
def actualKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : AcceptedKeyLabel P F K → HermitianTC E :=
  fun j => publicJointBlocks p hash
    (fun zz => (decodedKernel P).mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

def idealKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : AcceptedKeyLabel P F K → HermitianTC E :=
  fun j => publicJointIdealBlocks p hash
    (fun zz => (decodedKernel P).mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

omit [SeparableSpace E] [Fintype K] [Fintype F] in
theorem actualKeyBlocks_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) (j : AcceptedKeyLabel P F K) :
    actualKeyBlocks P p hash w j = P.actualKeyBlocks p hash w (keyEquiv P F K j) := by
  simp only [actualKeyBlocks, decodedKernel_mapDensity_relabel]
  rfl

omit [SeparableSpace E] [Fintype F] in
theorem idealKeyBlocks_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) (j : AcceptedKeyLabel P F K) :
    idealKeyBlocks P p hash w j = P.idealKeyBlocks p hash w (keyEquiv P F K j) := by
  simp only [idealKeyBlocks, decodedKernel_mapDensity_relabel]
  rfl

def actualAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (AcceptedKeyLabel P F K) E) :=
  diagonalAssembly (actualKeyBlocks P p hash w)

def idealAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (AcceptedKeyLabel P F K) E) :=
  diagonalAssembly (idealKeyBlocks P p hash w)

omit [SeparableSpace E] in
/-- Exact accepted operator-state transport, including both keys and actual
Eve. This equality is stronger than acceptance-probability correspondence. -/
theorem actualAcceptedKeyState_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    actualAcceptedKeyState P p hash w = diagonalAssembly (fun j =>
      diagonalBlock (keyEquiv P F K j) (P.actualAcceptedKeyState p hash w)) := by
  apply congrArg diagonalAssembly
  funext j
  rw [KernelProtocol.actualAcceptedKeyState, diagonalBlock_diagonalAssembly]
  exact actualKeyBlocks_relabel P p hash w j

omit [SeparableSpace E] in
theorem idealAcceptedKeyState_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    idealAcceptedKeyState P p hash w = diagonalAssembly (fun j =>
      diagonalBlock (keyEquiv P F K j) (P.idealAcceptedKeyState p hash w)) := by
  apply congrArg diagonalAssembly
  funext j
  rw [KernelProtocol.idealAcceptedKeyState, diagonalBlock_diagonalAssembly]
  exact idealKeyBlocks_relabel P p hash w j

omit [SeparableSpace E] [Fintype F] in
/-- The new ideal uses a correlated uniform key pair and the ACTUAL accepted
Eve/transcript marginal, with the accepted mass left subnormalised. -/
theorem idealKeyBlocks_actual_retained (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) (f : F) (a b : K) (Q : Batch P) :
    idealKeyBlocks P p hash w ((f,(a,b)),Q) = if a = b then
      (Fintype.card K : ℝ)⁻¹ • ∑ ab, actualKeyBlocks P p hash w ((f,ab),Q) else 0 :=
  publicJointIdealBlocks_actual_retained p hash _ f a b

def actualFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (KeyOutputLabel P F K) E) :=
  withAbort ((abortKernel P).mapDensity w (recordMeasure n)) (actualKeyBlocks P p hash w)

def idealFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (KeyOutputLabel P F K) E) :=
  withAbort ((abortKernel P).mapDensity w (recordMeasure n)) (idealKeyBlocks P p hash w)

omit [SeparableSpace E] in
theorem actualFlagged_distance_eq_accepted (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖actualFlaggedKeyState P p hash w - idealFlaggedKeyState P p hash w‖ =
      ‖actualAcceptedKeyState P p hash w - idealAcceptedKeyState P p hash w‖ :=
  withAbort_distance _ _ _

omit [SeparableSpace E] in
theorem accepted_distance_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖actualAcceptedKeyState P p hash w - idealAcceptedKeyState P p hash w‖ =
      ‖P.actualAcceptedKeyState p hash w - P.idealAcceptedKeyState p hash w‖ := by
  simp only [actualAcceptedKeyState, idealAcceptedKeyState,
    KernelProtocol.actualAcceptedKeyState, KernelProtocol.idealAcceptedKeyState,
    ← diagonalAssembly_sub, diagonalAssembly_norm]
  simp_rw [actualKeyBlocks_relabel, idealKeyBlocks_relabel]
  exact (keyEquiv P F K).sum_comp (fun i => ‖P.actualKeyBlocks p hash w i - P.idealKeyBlocks p hash w i‖)

omit [SeparableSpace E] in
/-- The complete states differ between protocols, but each cancels its OWN
abort blocks. Their distinguishing norms therefore agree exactly. -/
theorem complete_distance_transfer (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖actualFlaggedKeyState P p hash w - idealFlaggedKeyState P p hash w‖ =
      ‖P.actualFlaggedKeyState p hash w - P.idealFlaggedKeyState p hash w‖ := by
  rw [actualFlagged_distance_eq_accepted, accepted_distance_relabel,
    P.actualFlagged_distance_eq_accepted]

theorem actualFlaggedKeyState_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    Positive (actualFlaggedKeyState P p hash w) := by
  apply diagonalAssembly_positive
  intro j
  cases j with
  | inl a => exact (abortKernel P).mapDensity_positive hi hwp a
  | inr b =>
      change Positive (actualKeyBlocks P p hash w b)
      rw [actualKeyBlocks_relabel]
      exact P.actualKeyBlocks_positive p hp hash hi hwp (keyEquiv P F K b)

theorem idealFlaggedKeyState_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    Positive (idealFlaggedKeyState P p hash w) := by
  apply diagonalAssembly_positive
  intro j
  cases j with
  | inl a => exact (abortKernel P).mapDensity_positive hi hwp a
  | inr b =>
      change Positive (idealKeyBlocks P p hash w b)
      rw [idealKeyBlocks_relabel]
      exact P.idealKeyBlocks_positive p hp hash hi hwp (keyEquiv P F K b)

theorem actualAcceptedKeyState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (actualAcceptedKeyState P p hash w) =
      ∑ i, realTrace ((acceptedKernel P).mapDensity w (recordMeasure n) i) := by
  have he : realTrace (actualAcceptedKeyState P p hash w) =
      realTrace (P.actualAcceptedKeyState p hash w) := by
    simp only [actualAcceptedKeyState, KernelProtocol.actualAcceptedKeyState, diagonalAssembly_trace]
    simp_rw [actualKeyBlocks_relabel]
    exact (keyEquiv P F K).sum_comp (fun i => realTrace (P.actualKeyBlocks p hash w i))
  rw [he, P.actualAcceptedKeyState_trace p hp hash hi hwp]
  simp_rw [acceptedKernel_mapDensity_relabel]
  exact ((rawTranscriptEquiv P).sum_comp (fun i => realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i))).symm

theorem idealAcceptedKeyState_trace [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (idealAcceptedKeyState P p hash w) =
      ∑ i, realTrace ((acceptedKernel P).mapDensity w (recordMeasure n) i) := by
  have he : realTrace (idealAcceptedKeyState P p hash w) =
      realTrace (P.idealAcceptedKeyState p hash w) := by
    simp only [idealAcceptedKeyState, KernelProtocol.idealAcceptedKeyState, diagonalAssembly_trace]
    simp_rw [idealKeyBlocks_relabel]
    exact (keyEquiv P F K).sum_comp (fun i => realTrace (P.idealKeyBlocks p hash w i))
  rw [he, P.idealAcceptedKeyState_trace p hp hash hi hwp]
  simp_rw [acceptedKernel_mapDensity_relabel]
  exact ((rawTranscriptEquiv P).sum_comp (fun i => realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i))).symm

theorem actualFlaggedKeyState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (actualFlaggedKeyState P p hash w) = ∫ xy, realTrace (w xy) ∂recordMeasure n := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition (acceptedKernel P) (abortKernel P)
    (accepted_abort_total_weight P) hi hwp
  rw [actualFlaggedKeyState, withAbort_trace]
  change (∑ a, realTrace ((abortKernel P).mapDensity w (recordMeasure n) a)) +
    realTrace (actualAcceptedKeyState P p hash w) = _
  rw [actualAcceptedKeyState_trace P p hp hash hi hwp, add_comm]
  exact hm

theorem idealFlaggedKeyState_trace [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (idealFlaggedKeyState P p hash w) = ∫ xy, realTrace (w xy) ∂recordMeasure n := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition (acceptedKernel P) (abortKernel P)
    (accepted_abort_total_weight P) hi hwp
  rw [idealFlaggedKeyState, withAbort_trace]
  change (∑ a, realTrace ((abortKernel P).mapDensity w (recordMeasure n) a)) +
    realTrace (idealAcceptedKeyState P p hash w) = _
  rw [idealAcceptedKeyState_trace P p hp hash hi hwp, add_comm]
  exact hm

def actualOutputMismatchMass (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : ℝ :=
  ∑ j : AcceptedKeyLabel P F K,
    if j.1.2.1 = j.1.2.2 then 0 else realTrace (actualKeyBlocks P p hash w j)

/-- Read final disagreement directly from the complete quantum output. -/
def outputMismatchMass (ρ : HermitianTC (Blocks (KeyOutputLabel P F K) E)) : ℝ :=
  ∑ j : AcceptedKeyLabel P F K,
    if j.1.2.1 = j.1.2.2 then 0 else realTrace (diagonalBlock (Sum.inr j) ρ)

omit [SeparableSpace E] in
theorem outputMismatchMass_actual (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    outputMismatchMass P (actualFlaggedKeyState P p hash w) =
      actualOutputMismatchMass P p hash w := by
  simp only [outputMismatchMass, actualFlaggedKeyState, withAbort,
    diagonalBlock_diagonalAssembly, Sum.elim_inr, actualOutputMismatchMass]

omit [SeparableSpace E] in
theorem actualOutputMismatchMass_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    actualOutputMismatchMass P p hash w = P.actualOutputMismatchMass p hash w := by
  unfold actualOutputMismatchMass KernelProtocol.actualOutputMismatchMass
  simp_rw [actualKeyBlocks_relabel]
  exact (keyEquiv P F K).sum_comp (fun i => if i.1.2.1 = i.1.2.2 then 0 else realTrace (P.actualKeyBlocks p hash w i))

theorem actualOutputMismatchMass_le (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    actualOutputMismatchMass P p hash w ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [actualOutputMismatchMass_relabel]
  exact P.actualOutputMismatchMass_le p hp hash hi hwp hm

end CVQKD.Batched

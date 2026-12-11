import CVQKD.Security.OutputProperties
import CVQKD.HolevoScore.Kernel.Output
import CVQKD.HolevoScore.Kernel.Prehash
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

theorem decodedBlocks_trace {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    (∑ zz, realTrace (P.decodedBlocks w zz)) =
      ∑ i, realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i) := by
  have he : (∑ zz, realTrace (P.decodedBlocks w zz)) =
      ∑ z, realTrace (bobMarginal (P.decodedBlocks w) z) := by
    simp only [bobMarginal, map_sum, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [he, P.decodedBlocks_bobMarginal hi hp]
  simp only [diagonalAssembly_trace, Fintype.sum_prod_type]

theorem actualAcceptedKeyState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.actualAcceptedKeyState p hash w) =
      ∑ i, realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i) := by
  have he := publicJoint_transcript_trace p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))
  change realTrace (P.actualAcceptedKeyState p hash w) =
    realTrace (publicJointState p hash (P.decodedBlocks w)) at he
  rw [he, publicJointState_trace p hp, P.decodedBlocks_trace hi hwp]

/-- Actual acceptance and all actual abort stages exhaust the input trace. -/
theorem actualFlaggedKeyState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.actualFlaggedKeyState p hash w) =
      ∫ xy, realTrace (w xy) ∂recordMeasure n := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition P.acceptedKernel P.abortKernel
    P.accepted_abort_total_weight hi hwp
  rw [actualFlaggedKeyState, withAbort_trace]
  change (∑ a, realTrace (P.abortKernel.mapDensity w (recordMeasure n) a)) +
    realTrace (P.actualAcceptedKeyState p hash w) = _
  rw [P.actualAcceptedKeyState_trace p hp hash hi hwp, add_comm]
  exact hm

omit [SeparableSpace E] [Fintype F] in
/-- The perfectly correlated uniform replacement keeps the actual Q marginal. -/
theorem idealKeyBlocks_actual_retained (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) (f : F) (a b : K) (Q : P.PublicTranscript) :
    P.idealKeyBlocks p hash w ((f,(a,b)),Q) = if a = b then
      (Fintype.card K : ℝ)⁻¹ • ∑ ab, P.actualKeyBlocks p hash w ((f,ab),Q) else 0 :=
  publicJointIdealBlocks_actual_retained p hash _ f a b


theorem idealKeyBlocks_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (j : P.AcceptedKeyLabel F K) : Positive (P.idealKeyBlocks p hash w j) :=
  (correlatedIdeal_positive _ (fun ab => pairHash_positive (hash j.1.1) _
    (fun zz => P.decodedKernel.mapDensity_positive hi hwp (zz.1,(zz.2,j.2))) ab) j.1.2).smul
      (hp.1 j.1.1)

theorem idealFlaggedKeyState_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    Positive (P.idealFlaggedKeyState p hash w) := by
  apply diagonalAssembly_positive
  intro j
  cases j with
  | inl a => exact P.abortKernel.mapDensity_positive hi hwp a
  | inr b => exact P.idealKeyBlocks_positive p hp hash hi hwp b

theorem idealAcceptedKeyState_trace [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.idealAcceptedKeyState p hash w) =
      ∑ i, realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i) := by
  have he := publicJointIdeal_transcript_trace p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))
  change realTrace (P.idealAcceptedKeyState p hash w) =
    realTrace (publicJointIdeal p hash (P.decodedBlocks w)) at he
  rw [he, publicJointIdeal_trace p hp, P.decodedBlocks_trace hi hwp]

theorem idealFlaggedKeyState_trace [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.idealFlaggedKeyState p hash w) =
      ∫ xy, realTrace (w xy) ∂recordMeasure n := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition P.acceptedKernel P.abortKernel
    P.accepted_abort_total_weight hi hwp
  rw [idealFlaggedKeyState, withAbort_trace]
  change (∑ a, realTrace (P.abortKernel.mapDensity w (recordMeasure n) a)) +
    realTrace (P.idealAcceptedKeyState p hash w) = _
  rw [P.idealAcceptedKeyState_trace p hp hash hi hwp, add_comm]
  exact hm

end CVQKD.HolevoScore.KernelProtocol

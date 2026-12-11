import CVQKD.Batched.Output

/-! Measurable scalar weights for every COMPLETE actual output block. The
integral identity below binds these weights to the quantum output, including
Eve and both keys; this is not a separate probabilistic model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V) {F K : Type*} [Fintype F] [Fintype K] [DecidableEq K]

def acceptedKeyWeight (p : F → ℝ) (hash : F → RawTargets n → K)
    (j : AcceptedKeyLabel P F K) (xy : Records n) : ℝ :=
  p j.1.1 * ∑ zz : RawTargets n × RawTargets n,
    if (hash j.1.1 zz.1, hash j.1.1 zz.2) = j.1.2 then
      (decodedKernel P).weight (zz.1,(zz.2,j.2)) xy else 0

def actualOutputWeight (p : F → ℝ) (hash : F → RawTargets n → K)
    (i : KeyOutputLabel P F K) : Records n → ℝ :=
  match i with
  | .inl a => (abortKernel P).weight a
  | .inr j => acceptedKeyWeight P p hash j

omit [Fintype F] [Fintype K] in
theorem acceptedKeyWeight_measurable (p : F → ℝ) (hash : F → RawTargets n → K)
    (j : AcceptedKeyLabel P F K) : Measurable (acceptedKeyWeight P p hash j) := by
  apply Measurable.const_mul _ _
  apply Finset.measurable_sum
  intro zz _
  by_cases h : (hash j.1.1 zz.1,hash j.1.1 zz.2) = j.1.2
  · simp only [h, ite_true]
    exact (decodedKernel P).measurable (zz.1,(zz.2,j.2))
  · simp only [h, ite_false]
    exact measurable_const

omit [Fintype F] [Fintype K] in
theorem actualOutputWeight_measurable (p : F → ℝ) (hash : F → RawTargets n → K)
    (i : KeyOutputLabel P F K) : Measurable (actualOutputWeight P p hash i) := by
  cases i with
  | inl a => exact (abortKernel P).measurable a
  | inr j => exact acceptedKeyWeight_measurable P p hash j

omit [Fintype F] [Fintype K] in
theorem actualOutputWeight_nonneg (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (hash : F → RawTargets n → K) (i : KeyOutputLabel P F K) (xy : Records n) :
    0 ≤ actualOutputWeight P p hash i xy := by
  cases i with
  | inl a => exact (abortKernel P).nonneg a xy
  | inr j =>
      apply mul_nonneg (hp _)
      apply Finset.sum_nonneg
      intro zz _
      split_ifs
      · exact (decodedKernel P).nonneg _ xy
      · exact le_rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

omit [Fintype F] [Fintype K] in
theorem acceptedKeyWeight_integral (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hw : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (j : AcceptedKeyLabel P F K) :
    densityIntegral (selectedDensity (acceptedKeyWeight P p hash j) w) (recordMeasure n) =
      actualKeyBlocks P p hash w j := by
  let a (zz : RawTargets n × RawTargets n) (xy : Records n) : HermitianTC E :=
    if (hash j.1.1 zz.1,hash j.1.1 zz.2) = j.1.2 then
      selectedDensity ((decodedKernel P).weight (zz.1,(zz.2,j.2))) w xy else 0
  have ha (zz) : Integrable (a zz) (recordMeasure n) := by
    dsimp [a]
    split_ifs
    · exact (decodedKernel P).integrable_weighted hi _
    · exact integrable_zero _ _ _
  have hpos (zz) : ∀ᵐ xy ∂recordMeasure n, Positive (a zz xy) := by
    dsimp [a]
    split_ifs
    · exact selectedDensity_positive (Eventually.of_forall ((decodedKernel P).nonneg _)) hw
    · exact Eventually.of_forall (fun _ => positive_zero)
  have he : selectedDensity (acceptedKeyWeight P p hash j) w =
      fun xy => p j.1.1 • ∑ zz, a zz xy := by
    funext xy
    simp only [selectedDensity, acceptedKeyWeight, mul_smul, Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro zz _
    dsimp [a, selectedDensity]
    split_ifs <;> simp only [zero_smul]
  rw [he, densityIntegral_smul
    (integrable_finsetSum Finset.univ (fun zz _ => ha zz))
    (by
      have h := (ae_all_iff.mpr hpos)
      filter_upwards [h] with xy hxy
      unfold Positive
      rw [map_sum]
      exact ContinuousLinearMap.isPositive_sum Finset.univ (fun zz _ => hxy zz)) (hp _),
    densityIntegral_finset_sum Finset.univ a (fun zz _ => ha zz) (fun zz _ => hpos zz)]
  unfold actualKeyBlocks publicJointBlocks pairHash pushforward
  congr 1
  apply Finset.sum_congr rfl
  intro zz _
  dsimp [a]
  split_ifs
  · rfl
  · exact densityIntegral_zero _

/-- Measurability and positivity refer to the actual complete operator map:
every diagonal block is the positive integral of its scalar output weight. -/
theorem actualOutputWeight_integral (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hw : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (i : KeyOutputLabel P F K) :
    diagonalBlock i (actualFlaggedKeyState P p hash w) =
      densityIntegral (selectedDensity (actualOutputWeight P p hash i) w) (recordMeasure n) := by
  cases i with
  | inl a =>
      simp only [actualFlaggedKeyState, withAbort, diagonalBlock_diagonalAssembly,
        Sum.elim_inl, actualOutputWeight, FiniteClassicalKernel.mapDensity]
  | inr j =>
      simp only [actualFlaggedKeyState, withAbort, diagonalBlock_diagonalAssembly,
        Sum.elim_inr, actualOutputWeight]
      exact (acceptedKeyWeight_integral P p hp hash hi hw j).symm

end CVQKD.Batched

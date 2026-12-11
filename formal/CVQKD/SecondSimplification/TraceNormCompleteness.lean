import CVQKD.TraceClass.PositiveSeries
import Mathlib.Analysis.Normed.Group.Completeness

/-! Completeness of the existing Hermitian trace norm. Positive summation
uses the ambient operator integral and positive-trace Tonelli proved before
any completeness instance for this space. No assertion concerns the inherited
operator norm on `TC H`. Import this module explicitly to activate the instance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

/-- Every norm-absolutely-summable sequence converges in the genuine unhalved
trace norm. The two positive sums exist by the pre-completeness integral. -/
theorem hermitianTC_summable_of_norm {u : ℕ → HermitianTC H}
    (hu : Summable (fun j => ‖u j‖)) : Summable u := by
  have hdec (j : ℕ) : ∃ A B : HermitianTC H,
      Positive A ∧ Positive B ∧ u j = A - B ∧
        realTrace A + realTrace B < ‖u j‖ + (1 / (2 : ℝ)) ^ j :=
    exists_decomposition_lt (lt_add_of_pos_right _ (by positivity))
  choose A B hA hB hAB hcost using hdec
  have hmajor := hu.add summable_geometric_two
  have hAs : Summable (fun j => ‖A j‖) := by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg (A j)) _ hmajor
    intro j
    change traceNorm (A j) ≤ _
    rw [(hA j).traceNorm_eq]
    linarith [(hB j).trace_nonneg, hcost j]
  have hBs : Summable (fun j => ‖B j‖) := by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg (B j)) _ hmajor
    intro j
    change traceNorm (B j) ≤ _
    rw [(hB j).traceNorm_eq]
    linarith [(hA j).trace_nonneg, hcost j]
  have hsumA := densityIntegral_count_hasSum (integrable_count_iff.mpr hAs) hA
  have hsumB := densityIntegral_count_hasSum (integrable_count_iff.mpr hBs) hB
  exact (hsumA.sub hsumB).summable.congr (fun j => (hAB j).symm)

/-- The proof closes the actual trace-norm metric, without assuming its own
conclusion in a typeclass hypothesis. -/
theorem hermitianTC_completeSpace : CompleteSpace (HermitianTC H) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  exact ⟨∑' j, u j, (hermitianTC_summable_of_norm hu).hasSum.tendsto_sum_nat⟩

instance traceNormCompleteSpace : CompleteSpace (HermitianTC H) :=
  hermitianTC_completeSpace

end CVQKD.SecondSimplification

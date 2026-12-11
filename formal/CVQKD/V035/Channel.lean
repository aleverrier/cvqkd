import CVQKD.SecondSimplification.SourcePM

/-! A CPTP attack with a normalised source already forces Eve's output space
to be nonzero. This discharges the auxiliary Nontrivial instance used by the
purification construction instead of restricting the final attack theorem. -/
noncomputable section
open MeasureTheory TopologicalSpace
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.SecondSimplification

theorem eve_nontrivial_of_attack {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
    (n : ℕ) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E) : Nontrivial E := by
  classical
  by_contra hn
  have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hn
  have hz (xy : Records n) : CVQKD.Channels.mixedPMDensity n sourceParameter attack xy = 0 := by
    apply operator_injective
    ext x
    exact Subsingleton.elim _ _
  have h := mixedPMDensity_trace_traceLimit n sourceParameter attack
  simp [hz, realTrace] at h

end CVQKD.V035

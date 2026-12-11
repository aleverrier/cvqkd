import CVQKD.SecondSimplification.SourceFinite

/-! The actual finite-ancillary outputs define a positive trace-one limit in
the genuine Hermitian trace norm. Only the source vector's squared-summable
coefficients enter this construction and its conditional identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels
  CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement
  CVQKD.VirtualSymmetry CVQKD.Heterodyne ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [SeparableSpace G]

omit [SeparableSpace G] in
theorem finiteSourceState_cauchy (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : CauchySeq (finiteSourceState n p N) := by
  have hc : CauchySeq (fun L => rankOneHermitian (evePhotonCutoff L (source n p))) :=
    ((continuous_rankOneHermitian.tendsto _).comp (evePhotonCutoff_tendsto (source n p))).cauchySeq
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨L, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  exact (finiteSourceState_pair_bound n p N i j).trans_lt
    (by simpa only [dist_eq_norm] using hL i hi j hj)

def sourceTraceLimit (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    HermitianTC (EveSpace (Occupation (Fin n)) G) :=
  limUnder atTop (finiteSourceState n p N)

theorem finiteSourceState_tendsto_traceLimit (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Tendsto (finiteSourceState n p N) atTop (𝓝 (sourceTraceLimit n p N)) :=
  (finiteSourceState_cauchy n p N).tendsto_limUnder

theorem sourceTraceLimit_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : Positive (sourceTraceLimit n p N) := by
  apply (nonneg_iff_isPositive _).mp
  exact isClosed_Ici.mem_of_tendsto
    (operatorCLM.continuous.tendsto _ |>.comp (finiteSourceState_tendsto_traceLimit n p N))
    (Eventually.of_forall fun L => (nonneg_iff_isPositive _).mpr (finiteSourceOutput_positive n p N L))

theorem sourceTraceLimit_trace (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : realTrace (sourceTraceLimit n p N) = 1 := by
  have ht (L : ℕ) : realTrace (finiteSourceState n p N L) =
      ∑ d ∈ cutoffSet (Fin n) L, ‖sourceCoeff n p d‖ ^ 2 := by
    change (trace (finiteSourceOutput n p N L)).re = _
    rw [finiteSourceOutput_trace]
    rfl
  have hleft := traceCLM.continuous.tendsto _ |>.comp (finiteSourceState_tendsto_traceLimit n p N)
  have hright := (hasSum_sourceCoeff_norm_sq n p).comp (cutoffSet_tendsto (Fin n))
  change Tendsto (fun L => realTrace (finiteSourceState n p N L)) atTop
    (𝓝 (realTrace (sourceTraceLimit n p N))) at hleft
  simp only [ht] at hleft
  exact tendsto_nhds_unique hleft hright

/-- Passing the bounded conditional sandwich and the channel contraction
through the trace-norm limit proves the full Alice-conditioned source identity. -/
theorem sourceTraceLimit_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) :
    sandwichMap (eveBra x) (sourceTraceLimit n p N) =
      N.hermitian (rankOneHermitian (eveBra x (source n p))) := by
  have he (L : ℕ) : sandwichMap (eveBra x) (finiteSourceState n p N L) =
      N.hermitian (rankOneHermitian (conditionalCutoff n p L x)) := by
    apply operator_injective
    exact congrArg (fun T : TC G => T.val) (finiteSourceOutput_conditional n p N L x)
  have hleft := (sandwichCLM (eveBra (E := G) x)).continuous.tendsto _ |>.comp
    (finiteSourceState_tendsto_traceLimit n p N)
  have hright := N.hermitian.continuous.tendsto _ |>.comp
    ((continuous_rankOneHermitian.tendsto _).comp (conditionalCutoff_tendsto n p x))
  change Tendsto (fun L => sandwichMap (eveBra x) (finiteSourceState n p N L)) atTop
    (𝓝 (sandwichMap (eveBra x) (sourceTraceLimit n p N))) at hleft
  simp only [he] at hleft
  exact tendsto_nhds_unique hleft hright

theorem sourceTraceLimit_alice (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) :
    sandwichMap (eveBra (opticalCoherent x)) (sourceTraceLimit n p N) =
      conditionalScalar n p x ^ 2 •
        N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x))) := by
  rw [sourceTraceLimit_conditional, aliceBra_source, rankOneHermitian_smul_complex, map_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Compatibility only: uniqueness identifies the new trace-norm construction
with the independently defined old source. This bridge uses the old ambient
series convergence and is kept off the replacement conditional-proof route. -/
theorem sourceTraceLimit_eq_existing (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : sourceTraceLimit n p N = sourceState n p N := by
  apply operator_injective
  have hnew := operatorCLM.continuous.tendsto _ |>.comp (finiteSourceState_tendsto_traceLimit n p N)
  exact tendsto_nhds_unique hnew (finiteSourceOutput_operator_tendsto n p N)

end CVQKD.SecondSimplification

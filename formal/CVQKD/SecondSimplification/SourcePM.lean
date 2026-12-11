import CVQKD.SecondSimplification.SourceLimit
import CVQKD.Channels.Protocol

/-! Actual native prepare-and-measure consumers of the trace-norm source
limit. The physical channel, preparation law, retained records and final output
definitions are unchanged. The old source-series compatibility bridge is not
used to derive the replacement source or native output identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels
  CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement
  CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security
  CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

def mixedTraceState (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    HermitianTC (EveSpace (Occupation (ABModes n)) E) :=
  sandwichMap (abEveSplit (E := E) n).symm.toLinearIsometry.toContinuousLinearMap
    (sourceTraceLimit n p N)

theorem mixedTraceState_positive (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Positive (mixedTraceState n p N) := sandwichMap_positive _ (sourceTraceLimit_positive n p N)

theorem mixedTraceState_trace (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    realTrace (mixedTraceState n p N) = 1 := by
  have h := congrArg Complex.re (trace_isometry
    (abEveSplit (E := E) n).symm.toLinearIsometry (toTC (sourceTraceLimit n p N)))
  change realTrace (mixedTraceState n p N) = realTrace (sourceTraceLimit n p N) at h
  exact h.trans (sourceTraceLimit_trace n p N)

/-- The full retained-record optical density is identified directly from the
new conditional limit theorem, including both pi factors and conjugations. -/
theorem mixedTraceState_density (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    rawDensity n (mixedTraceState n p N) = mixedPMDensity n p N := by
  funext z
  rw [rawDensity, mixedTraceState, sandwichMap_comp, mixed_record_bra,
    ← sandwichMap_comp, sourceTraceLimit_alice, map_smul, smul_smul]
  simp only [mixedPMDensity, preparedDensity, aliceDensity, aliceBra_source,
    norm_smul, opticalCoherent_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [pow_mul, pow_two, mul_pow, mul_inv_rev]
  ring

theorem mixedPMDensity_integrable_traceLimit (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Integrable (mixedPMDensity n p N) (recordMeasure n) := by
  rw [← mixedTraceState_density]
  exact integrable_rawDensity n _

theorem mixedPMDensity_trace_traceLimit (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    (∫ z, realTrace (mixedPMDensity n p N z) ∂recordMeasure n) = 1 := by
  rw [← mixedTraceState_density, recordMeasure,
    integral_rawDensity_trace n (mixedTraceState_positive n p N), mixedTraceState_trace]

theorem weighted_mixedPMDensity_integrable_traceLimit (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (w : Records n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w z • mixedPMDensity n p N z) (recordMeasure n) := by
  have hf := mixedPMDensity_integrable_traceLimit n p N
  apply hf.norm.mono' (hw.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change ‖w z • mixedPMDensity n p N z‖ ≤ ‖mixedPMDensity n p N z‖
    rw [norm_smul, Real.norm_of_nonneg (hw0 z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 z)

theorem weighted_nativeDensity_integrable_traceLimit (n : ℕ) (p : Parameter)
    (N : BlockChannel n E) (w : Records n → ℝ)
    (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w ((recordPreparation n p).symm z) • mixedModulationDensity n p N z)
      (recordMeasure n) := by
  apply (integrable_transport_iff (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p)
    (recordMeasure n) (recordMeasure n) (pow_pos p.pos _) (recordPreparation_map_volume n p) _).mp
  rw [mixed_weighted_coordinate_identity]
  exact weighted_mixedPMDensity_integrable_traceLimit n p N w hw hw0 hw1

omit [SeparableSpace E] in
/-- This change of coordinates is a direct identity between the two existing
physical density definitions; it does not invoke either EB source construction. -/
theorem nativeKernel_output_direct {n : ℕ} {I : Type*} [Fintype I] (p : Parameter)
    (N : BlockChannel n E) (K : FiniteClassicalKernel (Records n) I) :
    (nativeKernel p K).mapDensity (mixedModulationDensity n p N) (recordMeasure n) =
      K.mapDensity (mixedPMDensity n p N) (recordMeasure n) := by
  funext i
  change densityIntegral (fun z => K.weight i ((recordPreparation n p).symm z) •
    mixedModulationDensity n p N z) (recordMeasure n) =
    densityIntegral (fun z => K.weight i z • mixedPMDensity n p N z) (recordMeasure n)
  calc
    _ = densityIntegral (fun z => p.val ^ (2 * n) •
        (K.weight i ((recordPreparation n p).symm (recordPreparation n p z)) •
          mixedModulationDensity n p N (recordPreparation n p z))) (recordMeasure n) :=
      (densityIntegral_transport (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p)
        (recordMeasure n) (recordMeasure n) (pow_pos p.pos _) (recordPreparation_map_volume n p)
        (fun z => K.weight i ((recordPreparation n p).symm z) • mixedModulationDensity n p N z)).symm
    _ = _ := congrArg (fun f => densityIntegral f (recordMeasure n))
      (mixed_weighted_coordinate_identity n p N (K.weight i))

/-- Compatibility is proved separately and is not a premise of the preferred
native endpoint or its retained-record source-replacement proof. -/
theorem mixedTraceState_eq_existing (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    mixedTraceState n p N = mixedAttackedState n p N := by
  rw [mixedTraceState, sourceTraceLimit_eq_existing]
  rfl

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol n m r q V)
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

omit [SeparableSpace E] in
theorem nativeActualFlaggedState_eq_direct (p₀ : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeActualFlaggedState P p₀ N p hash = P.actualFlaggedKeyState p hash (mixedPMDensity n p₀ N) := by
  simp only [nativeActualFlaggedState, nativeKernel_output_direct, ReconciliationProtocol.actualFlaggedKeyState]
  rfl

omit [SeparableSpace E] in
theorem nativeIdealFlaggedState_eq_direct (p₀ : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeIdealFlaggedState P p₀ N p hash = P.idealFlaggedKeyState p hash (mixedPMDensity n p₀ N) := by
  simp only [nativeIdealFlaggedState, nativeKernel_output_direct, ReconciliationProtocol.idealFlaggedKeyState]
  rfl

end CVQKD.SecondSimplification

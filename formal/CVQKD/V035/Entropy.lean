import CVQKD.V035.Resource

/-! Witnessed min-entropy bounds for the actual good pre-hashing map.  This
file records the precise operator certificate used by extraction; it does not
define an entropy optimization or claim a proved equivalence with one. The
classical transcript is finite, while Eve remains an arbitrary separable
Hilbert space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Components CVQKD.Amplitude CVQKD.SecondSimplification
  CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Integration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Explicit feasible reference for the usual cq min-entropy inequality.
No existence or finiteness of a supremum is part of this definition. -/
def WitnessedMinEntropyBound {Z Q : Type*} [Fintype Q]
    (w : Z × Q → HermitianTC E) (h : ℝ) : Prop :=
  ∃ S : Q → HermitianTC E,
    (∀ Q, Positive (S Q)) ∧ (∑ Q, realTrace (S Q)) ≤ 1 ∧
    ∀ z Q, operator (w (z,Q)) ≤ (2 : ℝ) ^ (-h) • operator (S Q)

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The actual good pre-hashing blocks with the literal batched public
transcript. This exact bijection removes only the two constant Unit flags. -/
def goodPrehashBlocks (P : CVQKD.HolevoScore.KernelProtocol n m r q V)
    (Ω : Records n → HermitianTC E) : RawTargets n × CVQKD.Batched.Batch P → HermitianTC E :=
  fun i => P.goodKernel.mapDensity Ω (recordMeasure n) (CVQKD.Batched.rawTranscriptEquiv P i)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The leakage coefficient is exactly the v0.35 witnessed entropy exponent;
subtraction is in the reals, including when the bound is negative. -/
theorem prehashCoefficient_eq_entropy
    (P : CVQKD.HolevoScore.KernelProtocol n m r q V)
    (cutoff : ℕ) (η t chiBar : ℝ) (hc : 0 < deFinettiCoefficient n cutoff η) :
    P.prehashCoefficient (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t) =
      (2 : ℝ) ^ (-(2*n - n*chiBar - CVQKD.Batched.deltaFin n cutoff η t - m - r)) := by
  unfold CVQKD.HolevoScore.KernelProtocol.prehashCoefficient
  apply Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul hc.ne' (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)]
  push_cast
  unfold exponent CVQKD.Batched.deltaFin
  ring

variable [SeparableSpace E]

/-- The same full-record witness is processed by Alice's actual decision
kernel. It keeps mass at most one, charges an allowance of m+r bits, and is at unhalved
distance at most epsilonRed from the actual good branch. Independent public
seeds incur no cardinality penalty. -/
theorem normalized_good_prehash_witness
    (P : CVQKD.V035.Protocol n m r q V)
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : CVQKD.HolevoScore.StrictPhysical reference)
    (kappaH c : ℝ) (hkappaH : 0 < kappaH)
    (hc : CVQKD.HolevoScore.explicitIntercept reference ≤ c)
    (hround : ((P.data.score.scale kappaH).difference
      (CVQKD.HolevoScore.explicitGradient reference)).psd)
    (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar) :
    ∃ W : Records n → HermitianTC E,
      Integrable W (recordMeasure n) ∧
      (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
      (∫ z, ‖P.data.toKernel.test.event.indicator
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack) z - W z‖ ∂recordMeasure n) ≤
          CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u ∧
      (∀ i, Positive (goodPrehashBlocks P.data.toKernel W i)) ∧
      (∑ i, realTrace (goodPrehashBlocks P.data.toKernel W i)) ≤ 1 ∧
      (∑ i, ‖goodPrehashBlocks P.data.toKernel
        (CVQKD.Channels.mixedPMDensity n sourceParameter attack) i -
          goodPrehashBlocks P.data.toKernel W i‖) ≤
            CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u ∧
      WitnessedMinEntropyBound (goodPrehashBlocks P.data.toKernel W)
        (2*n - n*chiBar - CVQKD.Batched.deltaFin n cutoff η t - m - r) := by
  let := normalizedMeasure_probability n P.data.toKernel.four_le_n hη0 hη1
  obtain ⟨W, σ, R, hi, hp, hm, _hei, he, hσ, hσn, hR, _hRf, _hRi, _hRp, _hRt, _hRm, hd⟩ :=
    normalized_joint_record_resource P sourceParameter attack cutoff η hη0 hη1 herr
      t u chiBar ht hu hun reference href kappaH c hkappaH hc hround hcap
  have hσ0 := hσn.mono (fun _ h => h.1)
  have hσ1 := hσn.mono (fun _ h => h.2)
  rw [← resourceCoefficient_eq n cutoff η t chiBar
    (deFinettiCoefficient_pos n P.data.toKernel.four_le_n cutoff hη0 hη1 herr)] at hd
  have hwidth : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ =>
      lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => W (x,y)) volume) ≤
        (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t) •
          operator (gaussianEveReference n bobVariance σ (normalizedMeasure n η) y) := by
    filter_upwards [hd, ae_swap_fibers hp] with y hy hpy
    rw [densityIntegral_eq_bochner hy.1 hpy]
    simpa only [hR y, gaussianEveReference] using hy.2
  let Ω := CVQKD.Channels.mixedPMDensity n sourceParameter attack
  have hΩi : Integrable Ω (recordMeasure n) := CVQKD.Channels.integrable_mixedPMDensity n sourceParameter attack
  have hΩp : ∀ᵐ z ∂recordMeasure n, Positive (Ω z) :=
    Eventually.of_forall (CVQKD.Channels.mixedPMDensity_positive n sourceParameter attack)
  have hAi := hΩi.indicator P.data.toKernel.test.measurable_event
  have hAp : ∀ᵐ z ∂recordMeasure n, Positive (P.data.toKernel.test.event.indicator Ω z) := by
    filter_upwards [hΩp] with z hz
    by_cases hA : z ∈ P.data.toKernel.test.event
    · simpa only [Set.indicator_of_mem hA] using hz
    · simp only [Set.indicator_of_notMem hA]
      exact positive_zero
  obtain ⟨hsp, hst, hWp, hWm, hWd, hdist⟩ := P.data.toKernel.fullWitness_prehash_subnormal
    actual_covariance_measurable.2.1 hwidth hσ hσ0 hσ1
    (P.data.toKernel.test.event.indicator Ω) W hAi hi hAp hp hm
    (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t)
    (CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u) he hdom
  have hsame : P.data.toKernel.goodKernel.mapDensity
      (P.data.toKernel.test.event.indicator Ω) (recordMeasure n) =
      P.data.toKernel.goodKernel.mapDensity Ω (recordMeasure n) :=
    P.data.toKernel.goodKernel_virtual_indicator_eq Ω
  rw [hsame] at hdist
  have hcoeff := prehashCoefficient_eq_entropy P.data.toKernel cutoff η t chiBar
    (deFinettiCoefficient_pos n P.data.toKernel.four_le_n cutoff hη0 hη1 herr)
  refine ⟨W, hi, hp, hm, he, fun i => hWp _, ?_, ?_, ?_⟩
  · exact ((CVQKD.Batched.rawTranscriptEquiv P.data.toKernel).sum_comp
      (fun i => realTrace (P.data.toKernel.goodKernel.mapDensity W (recordMeasure n) i))).trans_le hWm
  · exact ((CVQKD.Batched.rawTranscriptEquiv P.data.toKernel).sum_comp
      (fun i => ‖P.data.toKernel.goodKernel.mapDensity Ω (recordMeasure n) i -
        P.data.toKernel.goodKernel.mapDensity W (recordMeasure n) i‖)).trans_le hdist
  · refine ⟨fun Q => P.data.toKernel.prehashReference bobVariance σ (normalizedMeasure n η)
      (CVQKD.Batched.transcriptEquiv P.data.toKernel Q), fun Q => hsp _, ?_, ?_⟩
    · exact ((CVQKD.Batched.transcriptEquiv P.data.toKernel).sum_comp
        (fun Q => realTrace (P.data.toKernel.prehashReference bobVariance σ
          (normalizedMeasure n η) Q))).trans_le hst
    · intro z Q
      change operator (P.data.toKernel.goodKernel.mapDensity W (recordMeasure n)
        (z, CVQKD.Batched.transcriptEquiv P.data.toKernel Q)) ≤ _
      simpa only [hcoeff] using hWd z (CVQKD.Batched.transcriptEquiv P.data.toKernel Q)

end CVQKD.V035

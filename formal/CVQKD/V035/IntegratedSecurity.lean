import CVQKD.V035.OpticalInterface
import CVQKD.V035.ClassicalInterface
import CVQKD.V035.Output
import CVQKD.V035.Channel
import CVQKD.HolevoScore.NormalizedRounding
import CVQKD.Batched.Theorem

/-! Integrated v0.35 native prepare-and-measure joint-key security.
The Gaussian pointwise certificate, actual full-record optical construction,
and contributed general classical extraction theorem are composed explicitly. The test is normalised,
the strictly positive Holevo multiplier remains in the cap, and the global
analytic inequality is discharged by the constructed, symbolically rounded
tangent witness. Both keys, Eve, actual public marginal and abort outputs are
the existing literal batched output, not a surrogate accepted-only state. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.V035
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.Amplitude
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Fock
  CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components
  CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability
  CVQKD.Security CVQKD.Integration CVQKD.Energy

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- The main finite-key theorem, with the v0.35 key-length condition and error.
The finite-dimensional objects are classical messages only; Eve is an arbitrary
separable complex Hilbert space and the optical attack is a block CPTP map. -/
theorem integrated_finite_key_security
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
    (kappaH c : ℝ) (hkappaH : 0 < kappaH)
    (hc : explicitIntercept reference ≤ c)
    (hround : ((P.data.score.scale kappaH).difference (explicitGradient reference)).psd)
    (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2*n - n*chiBar - m - r - Batched.deltaFin n cutoff η t -
      2*Real.logb 2 (1/εPA)) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash -
      Batched.nativeIdealFlaggedState P.data.toKernel sourceParameter attack p hash‖ ≤
        Batched.epsilonRed n cutoff η P.data.A P.data.B t u + (2 : ℝ)^(-(r : ℤ)) + εPA/2 ∧
    Batched.outputMismatchMass P.data.toKernel
      (Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash) ≤
        (2 : ℝ)^(-(r : ℤ)) := by
  have : Nontrivial E := eve_nontrivial_of_attack n sourceParameter attack
  let := normalizedMeasure_probability n P.data.toKernel.four_le_n hη0 hη1
  obtain ⟨W, σ, resource⟩ := normalized_fullRecordProperties P sourceParameter attack
    cutoff η hη0 hη1 herr t u chiBar ht hu hun reference href kappaH c hkappaH hc hround hcap
  have hwidth : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ =>
      lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hlen' : (ell : ℝ) ≤ 2*n - (n*chiBar+Batched.deltaFin n cutoff η t) - m - r -
      2*Real.logb 2 (1/εPA) := by linarith
  have hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => W (x,y)) volume) ≤
        (2 : ℝ)^(n*chiBar+Batched.deltaFin n cutoff η t) •
          operator (gaussianEveReference n bobVariance σ (normalizedMeasure n η) y) :=
    resource.marginal_le
  have hsec := Batched.fullRecord_joint_key_abort P.data.toKernel
    actual_covariance_measurable.2.1 hwidth resource.component_measurable
    (resource.component_subnormalized.mono (fun _ h => h.1))
    (resource.component_subnormalized.mono (fun _ h => h.2))
    (CVQKD.Channels.mixedPMDensity n sourceParameter attack) W
    (mixedPMDensity_integrable_traceLimit n sourceParameter attack) resource.witness_integrable
    (Eventually.of_forall (CVQKD.Channels.mixedPMDensity_positive n sourceParameter attack))
    resource.witness_positive
    (le_of_eq (mixedPMDensity_trace_traceLimit n sourceParameter attack)) resource.witness_mass
    (n*chiBar+Batched.deltaFin n cutoff η t)
    (Batched.epsilonRed n cutoff η P.data.A P.data.B t u)
    resource.error_le hdom p hp hash hh ell hcard εPA hε hlen'
  refine ⟨?_, Batched.native_correctness P.data.toKernel sourceParameter attack p hp hash⟩
  rw [Batched.nativeActualFlaggedState_eq, Batched.nativeIdealFlaggedState_eq]
  exact hsec

/-- Constructive specialization: symbolic grid rounding discharges the
intercept, matrix-difference and positive-multiplier obligations. The remaining
score equality identifies the protocol's actual fixed test, rather than
assuming any Holevo or concentration conclusion. -/
theorem integrated_finite_key_security_grid
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
    (grid : ℝ) (hgrid : 0 < grid)
    (hscore : P.data.score = ((explicitGradient reference).gridRound grid).normalized)
    (hcap : gridCeil grid (explicitIntercept reference) +
      ((explicitGradient reference).gridRound grid).mB * P.data.tau / kappaMinus n u ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2*n - n*chiBar - m - r - Batched.deltaFin n cutoff η t -
      2*Real.logb 2 (1/εPA)) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash -
      Batched.nativeIdealFlaggedState P.data.toKernel sourceParameter attack p hash‖ ≤
        Batched.epsilonRed n cutoff η P.data.A P.data.B t u + (2 : ℝ)^(-(r : ℤ)) + εPA/2 ∧
    Batched.outputMismatchMass P.data.toKernel
      (Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash) ≤
        (2 : ℝ)^(-(r : ℤ)) := by
  let M := (explicitGradient reference).gridRound grid
  have hd : (M.difference (explicitGradient reference)).psd :=
    (explicitGradient reference).gridRound_difference_psd hgrid
  have hB : 0 < M.mB := rounded_bob_pos href M hd
  apply integrated_finite_key_security P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun reference href M.mB (gridCeil grid (explicitIntercept reference))
    hB (le_gridCeil hgrid _) ?_ hcap p hp hash hh ell hcard εPA hε hlen
  rw [hscore]
  change (((M.rescale M.mB).scale M.mB).difference (explicitGradient reference)).psd
  rw [M.rescale_scale hB.ne']
  exact hd

end CVQKD.V035

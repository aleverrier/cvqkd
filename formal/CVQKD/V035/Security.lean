import CVQKD.V035.Protocol
import CVQKD.V035.Channel
import CVQKD.HolevoScore.NormalizedRounding
import CVQKD.Batched.Theorem

/-! v0.35 native prepare-and-measure joint-key security. The test is normalised,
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
theorem finite_key_security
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
  have hl : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1/εPA) := by
    unfold Batched.deltaFin at hlen
    unfold exponent
    linarith
  have hchi : ∀ Λ : ParameterMatrix, (1-Λ*Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.data.score.region n u P.data.tau →
        componentCovarianceHolevoBits Λ ≤ chiBar := by
    intro Λ _hΛ hg
    rw [← JointHolevoPilot.scalarHolevo_component]
    exact scaled_region_holevo_bound href P.data.score kappaH hkappaH c hc hround
      n u P.data.tau chiBar hcap hg
  exact ⟨Batched.pm_cptp_native_score_protocol_joint_key_abort P.data sourceParameter attack
    cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hl,
    Batched.native_correctness P.data.toKernel sourceParameter attack p hp hash⟩

/-- Constructive specialization: symbolic grid rounding discharges the
intercept, matrix-difference and positive-multiplier obligations. The remaining
score equality identifies the protocol's actual fixed test, rather than
assuming any Holevo or concentration conclusion. -/
theorem finite_key_security_grid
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
  apply finite_key_security P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun reference href M.mB (gridCeil grid (explicitIntercept reference))
    hB (le_gridCeil hgrid _) ?_ hcap p hp hash hh ell hcard εPA hε hlen
  rw [hscore]
  change (((M.rescale M.mB).scale M.mB).difference (explicitGradient reference)).psd
  rw [M.rescale_scale hB.ne']
  exact hd

end CVQKD.V035

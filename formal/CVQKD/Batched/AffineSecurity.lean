import CVQKD.Batched.Security
import CVQKD.HolevoScore.Kernel.Adapter
import CVQKD.HolevoScore.Kernel.Native
import CVQKD.HolevoScore.Kernel.Resource
import CVQKD.HolevoScore.Certificate
import CVQKD.HolevoScore.MajorantGradient

/-! Native score-protocol security from the actual score certificate. The
analytic Holevo cap is explicit in this modular statement; subsequent affine
and numerical specializations must discharge it. No component-tail or protocol
correspondence hypothesis is supplied by the caller. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Components CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
  CVQKD.Parallel.Probability CVQKD.Security CVQKD.Integration CVQKD.Energy
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem pm_cptp_native_affine_score_protocol_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference) (c : ℝ)
    (hc : explicitIntercept reference ≤ c)
    (hround : (P.score.difference (explicitGradient reference)).psd)
    (hcap : c + P.tau / CVQKD.Parallel.Probability.kappaMinus n u ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖CVQKD.Batched.nativeActualFlaggedState P.toKernel sourceParameter attack p hash -
      CVQKD.Batched.nativeIdealFlaggedState P.toKernel sourceParameter attack p hash‖ ≤
      amplitudeResourceError n cutoff η P.toKernel.test.radius (HolevoScore.componentError t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  apply pm_cptp_native_score_protocol_joint_key_abort P sourceParameter attack
    cutoff η hη0 hη1 herr t u chiBar ht hu hun ?_ p hp hash hh ell hcard εPA hε hlen
  intro Λ hΛ hregion
  rw [← JointHolevoPilot.scalarHolevo_component]
  have h := rounded_explicit_global_affine_majorant href P.score c hc hround hregion.1
  exact (h.trans (add_le_add_right hregion.2 c)).trans hcap

end CVQKD.Batched

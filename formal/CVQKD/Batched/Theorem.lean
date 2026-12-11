import CVQKD.Batched.AffineSecurity
import CVQKD.Batched.Properties

/-! The compact v0.25 Theorem 6.1 with its exact constants and both conclusions.
The only analytic premise here is the paper's global affine majorant; the
rounded-tangent endpoint discharges it using the established analytic proof. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.Amplitude
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability
  CVQKD.Security CVQKD.Integration CVQKD.Energy

def deltaFin (n cutoff : ℕ) (η t : ℝ) : ℝ :=
  ((2 + Real.sqrt 2) * Real.sqrt (n*t) + t) / Real.log 2 +
    Real.logb 2 (deFinettiCoefficient n cutoff η)

/-- `photonBallTail (2*n) (cutoff+1) R` is the proved rate-one Gamma lower
tail of shape `2*n+cutoff+1`; the photon cutoff is inclusive. -/
def epsilonRed (n cutoff : ℕ) (η A B t u : ℝ) : ℝ :=
  2 * Real.sqrt (photonBallTail (2*n) (cutoff+1) (n*(A+B))) +
    2 * Real.sqrt (deFinettiCoefficient n cutoff η * max (2*Real.exp (-t)) (Real.exp (-u)))

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Compact finite-key security and actual final-key correctness for the
explicit batched PREPARE-AND-MEASURE output, with arbitrary allowed attacks. -/
theorem theorem_6_1
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar c : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hglobal : ∀ g ∈ physicalParameters, JointHolevoPilot.scalarHolevo g ≤ c + P.score.value g)
    (hcap : c + P.tau / kappaMinus n u ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2^ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2*n - n*chiBar - m - r - deltaFin n cutoff η t -
      2*Real.logb 2 (1/εPA)) :
    (1/2 : ℝ) * ‖nativeActualFlaggedState P.toKernel sourceParameter attack p hash -
      nativeIdealFlaggedState P.toKernel sourceParameter attack p hash‖ ≤
        epsilonRed n cutoff η P.A P.B t u + (2 : ℝ)^(-(r : ℤ)) + εPA/2 ∧
    outputMismatchMass P.toKernel (nativeActualFlaggedState P.toKernel sourceParameter attack p hash) ≤
      (2 : ℝ)^(-(r : ℤ)) := by
  have hl : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1/εPA) := by
    unfold deltaFin at hlen
    unfold exponent
    linarith
  have hchi : ∀ Λ : ParameterMatrix, (1-Λ*Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.score.region n u P.tau → componentCovarianceHolevoBits Λ ≤ chiBar := by
    intro Λ _hΛ hg
    rw [← JointHolevoPilot.scalarHolevo_component]
    have hmajor := hglobal _ hg.1
    have hscore := hg.2
    linarith
  constructor
  · exact pm_cptp_native_score_protocol_joint_key_abort P sourceParameter attack cutoff η hη0 hη1 herr
      t u chiBar ht hu hun hchi p hp hash hh ell hcard εPA hε hl
  · exact native_correctness P.toKernel sourceParameter attack p hp hash

/-- The global affine hypothesis of Theorem 6.1 is discharged by the proved
tangent and PSD rounding construction on the full complex physical domain. -/
theorem theorem_6_1_rounded
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference) (c : ℝ)
    (hc : explicitIntercept reference ≤ c)
    (hround : (P.score.difference (explicitGradient reference)).psd)
    (hcap : c + P.tau / kappaMinus n u ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2^ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2*n - n*chiBar - m - r - deltaFin n cutoff η t -
      2*Real.logb 2 (1/εPA)) :
    (1/2 : ℝ) * ‖nativeActualFlaggedState P.toKernel sourceParameter attack p hash -
      nativeIdealFlaggedState P.toKernel sourceParameter attack p hash‖ ≤
        epsilonRed n cutoff η P.A P.B t u + (2 : ℝ)^(-(r : ℤ)) + εPA/2 ∧
    outputMismatchMass P.toKernel (nativeActualFlaggedState P.toKernel sourceParameter attack p hash) ≤
      (2 : ℝ)^(-(r : ℤ)) :=
  theorem_6_1 P sourceParameter attack cutoff η hη0 hη1 herr t u chiBar c ht hu hun
    (fun _ hg => rounded_explicit_global_affine_majorant href P.score c hc hround hg)
    hcap p hp hash hh ell hcard εPA hε hlen

end CVQKD.Batched

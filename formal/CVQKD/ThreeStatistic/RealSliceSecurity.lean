import CVQKD.ThreeStatistic.Security
import CVQKD.ThreeStatistic.RegionComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.ThreeStatistic
open CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Components CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
  CVQKD.Parallel.Probability CVQKD.Security CVQKD.Integration CVQKD.Energy JointHolevoPilot

/-- Connect the scalar majorant to the exact component expression used by the endpoint. -/
theorem component_holevo_of_real_slice (n : ℕ) (u : ℝ) (lo hi : Fin 3 → ℝ) (B : ℝ)
    (h : ∀ g ∈ confidenceSet3 n u lo hi, g 3 = 0 → scalarHolevo g ≤ B)
    (Λ : ParameterMatrix) (hg : componentParameters Λ ∈ confidenceSet3 n u lo hi) :
    componentCovarianceHolevoBits Λ ≤ B := by
  rw [← scalarHolevo_component]
  exact (uniform_holevo_real_slice_iff n u lo hi B).mpr h _ hg

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : Protocol3 n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem pm_cptp_native_three_statistic_real_slice_joint_key_abort
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ g ∈ confidenceSet3 n u P.rectangle.lower P.rectangle.upper,
      g 3 = 0 → scalarHolevo g ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - exponent n chiBar t -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖CVQKD.Channels.nativeActualFlaggedState P.asLegacy sourceParameter attack p hash -
      CVQKD.Channels.nativeIdealFlaggedState P.asLegacy sourceParameter attack p hash‖ ≤
      amplitudeResourceError n cutoff η P.asLegacy.energyRadius (componentError3 t u) +
        (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  exact pm_cptp_native_three_statistic_protocol_joint_key_abort P sourceParameter attack
    cutoff η hη0 hη1 herr t u chiBar ht hu hun
    (fun Λ _hΛ hg => component_holevo_of_real_slice n u P.rectangle.lower P.rectangle.upper
      chiBar hchi Λ hg) p hp hash hh ell hcard εPA hε hlen

end CVQKD.ThreeStatistic

import CVQKD.SecondSimplification.ProjectedReduction
import CVQKD.SecondSimplification.SubnormalHashing
import CVQKD.HolevoScore.Kernel.SubnormalPrehash
import CVQKD.HolevoScore.Kernel.GoodDiagonal
import CVQKD.Integration.ThresholdFields
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.Integration
open CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components
  CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Security
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.HolevoScore.KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

omit [Nontrivial E] in
/-- Narrow downstream bridge from a complete continuous-resource conclusion.
Only the good kernel is extracted; positive raw-bad mass is then charged once. -/
theorem subnormal_resource_joint_key_abort
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (b d : ℝ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1)
    (hresource : SubnormalResourceConclusion n cutoff η b d
      (P.test.event) bobVariance (ofPositive ρ hρ))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b -
      Real.logb 2 (deFinettiCoefficient n cutoff η) - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * ‖P.actualFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ)) -
      P.idealFlaggedKeyState p hash (rawDensity n (ofPositive ρ hρ))‖ ≤
      d + (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  let := normalizedMeasure_probability n P.four_le_n hη0 hη1
  have hA := P.test.measurable_event
  obtain ⟨W, σ, hi, hwp, hwm, _hei, he, hσm, hσn, hd⟩ :=
    hresource
  have hσp := hσn.mono (fun _ h => h.1)
  have hσt := hσn.mono (fun _ h => h.2)
  have hwidth : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hreal := integrable_acceptedDensity n hA (ofPositive ρ hρ)
  have hrealp : ∀ᵐ z ∂recordMeasure n,
      Positive (acceptedDensity n (P.test.event) (ofPositive ρ hρ) z) :=
    Eventually.of_forall (acceptedDensity_positive n _ hρ)
  obtain ⟨hsp, hst, hWp, hWm, hWd, hdist⟩ := P.fullWitness_prehash_subnormal
    actual_covariance_measurable.2.1 hwidth hσm hσp hσt
    (acceptedDensity n (P.test.event) (ofPositive ρ hρ)) W
    hreal hi hrealp hwp hwm
    (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b)
    (d) he hd
  have hsame : P.goodKernel.mapDensity
      (acceptedDensity n (P.test.event) (ofPositive ρ hρ)) (recordMeasure n) =
      P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) :=
    P.goodKernel_virtual_indicator_eq _
  rw [hsame] at hdist
  have hir : Integrable (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) := integrable_rawDensity n _
  have hpr : ∀ᵐ z ∂recordMeasure n, Positive (rawDensity n (ofPositive ρ hρ) z) :=
    Eventually.of_forall (rawDensity_positive n hρ)
  have hmr : (∫ z, realTrace (rawDensity n (ofPositive ρ hρ) z) ∂recordMeasure n) ≤ 1 := by
    change (∫ z, realTrace (rawDensity n (ofPositive ρ hρ) z) ∂volume.prod volume) ≤ 1
    rw [integral_rawDensity_trace n (ρ := ofPositive ρ hρ) hρ]
    exact htrace
  have hcp := deFinettiCoefficient_pos n P.four_le_n cutoff hη0 hη1 herr
  have hsec := subnormal_retained_extraction p hp hash hh ell hcard
    (P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n))
    (P.goodKernel.mapDensity W (recordMeasure n))
    (P.prehashReference bobVariance σ (normalizedMeasure n η))
    (P.prehashCoefficient (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b)) d
    hWp hsp hst (by unfold CVQKD.HolevoScore.KernelProtocol.prehashCoefficient; positivity)
    hWd hWm hdist
  have hpab := manuscript_key_length_pa_bound ell n m r (deFinettiCoefficient n cutoff η)
    (b) εPA hcp hε hlen
  unfold CVQKD.HolevoScore.KernelProtocol.prehashCoefficient at hsec
  have hgood : secrecyDefect p hash (fun z => diagonalAssembly (fun Q =>
      P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) (z,Q))) ≤
      d + εPA / 2 := by linarith
  have hj := publicJoint_distance_good_bad p hp hash
    (P.decodedBlocks (rawDensity n (ofPositive ρ hρ))) (P.decodedBlocks_positive hir hpr)
  simp_rw [P.decodedBlocks_diagonal] at hj
  rw [P.decodedBlocks_mismatchMass hir hpr] at hj
  have hb := P.actual_incorrectAccepted_mass_le hir hpr hmr
  rw [P.actualFlagged_distance_eq_accepted, P.actualAccepted_distance_eq_joint]
  linarith

end CVQKD.HolevoScore.KernelProtocol

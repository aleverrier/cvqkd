import CVQKD.Parallel.Reconciliation.Upstream
import CVQKD.Parallel.Reconciliation.PrehashCorrectness
import CVQKD.Parallel.Extraction.Composition
import CVQKD.Parallel.Extraction.PublicBlocks

/-! Actual full-transcript reconciliation followed by arbitrary-Eve hashing.
The continuous resource remains an explicit input until its certificate is built.
Acceptance is never normalized and the ideal retains the actual Eve marginal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Integration
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation

section FiniteTranscript
variable {Z C K F E : Type*} [Fintype Z] [Fintype C] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exact two finite-family interfaces compose, with no cost for retaining
C and no assumption that C is independent of the raw key. -/
theorem retained_transcript_extraction
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell)
    (ω good W : Z × C → HermitianTC E) (σ : C → HermitianTC E) (a d εbad : ℝ)
    (hW : ∀ i, Positive (W i)) (hσ : ∀ c, Positive (σ c))
    (hσtr : (∑ c, realTrace (σ c)) = 1) (ha : 0 ≤ a)
    (hdom : ∀ z c, operator (W (z,c)) ≤ a • operator (σ c))
    (hWmass : (∑ i, realTrace (W i)) ≤ 1)
    (hd : (∑ i, ‖good i - W i‖) ≤ d)
    (hbad : ∀ i, Positive (ω i - good i))
    (hbadmass : (∑ i, ‖ω i - good i‖) ≤ εbad) :
    secrecyDefect p h (fun z => diagonalAssembly (fun c => ω (z,c))) ≤
      d + εbad + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a) := by
  let assemble (f : Z × C → HermitianTC E) (z : Z) :=
    diagonalAssembly (fun c => f (z,c))
  have hadom (z : Z) : Positive (a • diagonalAssembly σ - assemble W z) := by
    have he : diagonalAssembly (fun c => a • σ c - W (z,c)) =
        a • diagonalAssembly σ - assemble W z := by
      have hm := (diagonalAssemblyCLM (J := C) (E := E)).map_sub (a • σ) (fun c => W (z,c))
      rw [map_smul] at hm
      simpa only [diagonalAssemblyCLM_apply, Pi.sub_def, Pi.smul_def, assemble] using hm
    rw [← he]
    apply diagonalAssembly_positive
    intro c
    apply (operator_le_iff_positive_sub (W (z,c)) (a • σ c)).mp
    simpa only [map_smul] using hdom z c
  have habad (z : Z) : Positive (assemble ω z - assemble good z) := by
    dsimp [assemble]
    rw [← diagonalAssembly_sub]
    exact diagonalAssembly_positive _ (fun c => hbad (z,c))
  apply conditional_extraction p hp h hh ell hcard (assemble ω) (assemble good) (assemble W)
    (diagonalAssembly σ) a d εbad
    (fun z => diagonalAssembly_positive _ (fun c => hW (z,c)))
    (diagonalAssembly_positive _ hσ) (by simpa only [diagonalAssembly_trace] using hσtr)
    ha hadom
  · simpa only [assemble, diagonalAssembly_trace, Fintype.sum_prod_type] using hWmass
  · simpa only [assemble, blockNorm, ← diagonalAssembly_sub, diagonalAssembly_norm,
      Fintype.sum_prod_type] using hd
  · exact habad
  · have he : (∑ z, realTrace (assemble ω z - assemble good z)) =
        ∑ i, ‖ω i - good i‖ := by
      simp only [assemble, ← diagonalAssembly_sub, diagonalAssembly_trace,
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro c _
      exact (hbad (z,c)).traceNorm_eq.symm
    rw [he]
    exact hbadmass

end FiniteTranscript

namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.Parallel.Reconciliation.ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

/-- Full continuous resource to the actual accepted protocol's secrecy bound.
All processing and incorrect-acceptance costs are derived for P. -/
theorem fullWitness_extraction
    {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hrm : (∫ xy, realTrace (real xy) ∂recordMeasure n) ≤ 1)
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (A d : ℝ) (hA : 0 ≤ A)
    (herr : (∫ xy, ‖real xy - witness xy‖ ∂recordMeasure n) ≤ d)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) :
    secrecyDefect p hash (fun z => diagonalAssembly (fun Q =>
      P.acceptedKernel.mapDensity real (recordMeasure n) (z,Q))) ≤
      d + (2 : ℝ) ^ (-(r : ℤ)) +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * P.prehashCoefficient A) := by
  obtain ⟨hsp,hst,hWp,hWm,hWd,herr'⟩ := P.fullWitness_prehash hs hs0 hσ hσ0 hσ1
    real witness hr hw hrp hwp hwm A d herr hdom
  have hbad := P.accepted_good_distance_le hr hrp hrm
  exact retained_transcript_extraction p hp hash hh ell hcard
    (P.acceptedKernel.mapDensity real (recordMeasure n))
    (P.goodKernel.mapDensity real (recordMeasure n))
    (P.goodKernel.mapDensity witness (recordMeasure n))
    (P.prehashReference s σ μ) (P.prehashCoefficient A) d ((2 : ℝ) ^ (-(r : ℤ)))
    hWp hsp hst (by unfold CVQKD.Parallel.Reconciliation.ReconciliationProtocol.prehashCoefficient; positivity)
    hWd hWm herr' hbad.1 hbad.2

open CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification

/-- Conditional formal deduction for the actual arbitrary-input protocol.
The ORIGINAL ComponentCertificates are still explicit hypotheses. This theorem
proves all downstream reconciliation, full-transcript and hashing composition. -/
theorem arbitraryInput_extraction [Nontrivial E]
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (δ b : ℝ) (hδ : 0 ≤ δ)
    (cert : ComponentCertificates n η (virtualGramEvent n P.rectangle.region) δ b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (ht : (trace ρ).re ≤ 1)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) :
    secrecyDefect p hash (fun z => diagonalAssembly (fun Q =>
      P.acceptedKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) (z,Q))) ≤
      P.continuousResourceError cutoff η δ + (2 : ℝ) ^ (-(r : ℤ)) +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell *
          P.prehashCoefficient (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b)) := by
  obtain ⟨W,σ,_hWi,_hWp,_hWm,hsp,hst,hWp,hWm,hWd,hd⟩ :=
    P.arbitraryInput_prehash cutoff η hη0 hη1 herr δ b hδ cert ρ hρ ht
  have hi : Integrable (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) :=
    integrable_rawDensity n _
  have hpos : ∀ᵐ xy ∂recordMeasure n, Positive (rawDensity n (ofPositive ρ hρ) xy) :=
    Eventually.of_forall (rawDensity_positive n hρ)
  have hm : (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂recordMeasure n) ≤ 1 := by
    change (∫ xy, realTrace (rawDensity n (ofPositive ρ hρ) xy) ∂volume.prod volume) ≤ 1
    rw [integral_rawDensity_trace n (ρ := ofPositive ρ hρ) hρ]
    exact ht
  have hbad := P.accepted_good_distance_le hi hpos hm
  have hc := deFinettiCoefficient_pos n P.four_le_n cutoff hη0 hη1 herr
  exact retained_transcript_extraction p hp hash hh ell hcard
    (P.acceptedKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n))
    (P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n))
    (P.goodKernel.mapDensity W (recordMeasure n))
    (P.prehashReference cert.width σ (normalizedMeasure n η))
    (P.prehashCoefficient (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b))
    (P.continuousResourceError cutoff η δ) ((2 : ℝ) ^ (-(r : ℤ)))
    hWp hsp hst (by unfold CVQKD.Parallel.Reconciliation.ReconciliationProtocol.prehashCoefficient; positivity)
    hWd hWm hd hbad.1 hbad.2

/-- The specified logarithmic key-length rule gives the exact tighter
privacy-amplification term, conditional only on the upstream certificate. -/
theorem arbitraryInput_extraction_key_length [Nontrivial E]
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (δ b : ℝ) (hδ : 0 ≤ δ)
    (cert : ComponentCertificates n η (virtualGramEvent n P.rectangle.region) δ b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (ht : (trace ρ).re ≤ 1)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b - Real.logb 2 (deFinettiCoefficient n cutoff η) -
      (m : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / εPA)) :
    secrecyDefect p hash (fun z => diagonalAssembly (fun Q =>
      P.acceptedKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) (z,Q))) ≤
      P.continuousResourceError cutoff η δ + (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  have hs := arbitraryInput_extraction P cutoff η hη0 hη1 herr δ b hδ cert ρ hρ ht
    p hp hash hh ell hcard
  have hpab := manuscript_key_length_pa_bound ell n m r (deFinettiCoefficient n cutoff η) b εPA
    (deFinettiCoefficient_pos n P.four_le_n cutoff hη0 hη1 herr) hε hlen
  unfold CVQKD.Parallel.Reconciliation.ReconciliationProtocol.prehashCoefficient at hs
  linarith

end ReconciliationProtocol
end CVQKD.Integration

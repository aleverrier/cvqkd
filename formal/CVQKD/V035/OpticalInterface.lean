import CVQKD.V035Parallel.Optical.Measurement
import CVQKD.V035Parallel.Optical.Recovery
import CVQKD.V035.Resource
import CVQKD.V035.GaussianInterface

/-! Constructive compatibility with the independent optical handoff.
The measured amplitudes and projected compression are the same actual maps.
The resource adapters preserve the identical W and sigma, including both
continuous records. They do not assume an L2 representative/Fubini certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Components CVQKD.Amplitude CVQKD.SecondSimplification
  CVQKD.Resolution CVQKD.Integration CVQKD.Parallel.Reconciliation

/-- Equality fixes the actual heterodyne phase, not only its rank-one state. -/
theorem optical_measuredAmplitude_eq (n : ℕ) (A : Set (Records n))
    (psi : PhysicalSpace n) :
    V035Parallel.Optical.measuredAmplitude n A psi =
      acceptedAmplitude n A (physicalEveEquiv n psi) := by
  funext z
  by_cases hz : z ∈ A
  · simp only [V035Parallel.Optical.measuredAmplitude, acceptedAmplitude,
      heterodyneAmplitude, Set.indicator_of_mem hz,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    norm_cast
  · simp only [V035Parallel.Optical.measuredAmplitude, acceptedAmplitude,
      Set.indicator_of_notMem hz]

/-- The imported generic compression is literally the existing finite-copy
projection. No complementary state is inserted into the auxiliary map. -/
theorem optical_projectedCompression_eq (n K : ℕ) :
    V035Parallel.Optical.projectedCompression (cutoffInclude (ABModes n) K) =
      copyProjectionCLM n K := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- The SAME W and sigma from the native resource satisfy every optical
handoff output field. Only Alice's record is integrated in marginal order. -/
theorem jointRecordResource_to_optical {n : ℕ} {η C d : ℝ}
    {A : Set (Records n)} {Ω : Records n → HermitianTC E}
    (h : JointRecordResource n η C d A Ω) :
    ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
      V035Parallel.Optical.FullRecordProperties n (normalizedMeasure n η)
        bobVariance σ (A.indicator Ω) W d C := by
  obtain ⟨W, σ, R, hi, hp, hm, hei, he, hσ, hσn, hR, hRf,
    hRi, hRp, _hRt, hRm, hd⟩ := h
  have hReq := funext hR
  rw [hReq] at hRi hRp hRm hd
  refine ⟨W, σ,
    { witness_integrable := hi
      witness_positive := hp
      witness_mass := hm
      error_integrable := hei
      error_le := he
      component_measurable := hσ
      component_subnormalized := hσn
      reference_fiber_integrable := hRf.mono (fun _ hy => hy.1)
      reference_integrable := hRi
      reference_positive := hRp
      reference_mass := hRm
      marginal_le := ?_ }⟩
  filter_upwards [hd, ae_swap_fibers hp] with y hy hpy
  rw [densityIntegral_eq_bochner hy.1 hpy]
  exact hy.2

/-- Conversely, the optical output supplies the native resource with its
literal Gaussian R. Its total trace identity is proved from the same sigma. -/
theorem optical_to_jointRecordResource {n : ℕ} {η C d : ℝ}
    [IsProbabilityMeasure (normalizedMeasure n η)] (hη1 : η < 1)
    {A : Set (Records n)} {Ω : Records n → HermitianTC E}
    {W : Records n → HermitianTC E} {σ : ParameterMatrix → HermitianTC E}
    (h : V035Parallel.Optical.FullRecordProperties n (normalizedMeasure n η)
      bobVariance σ (A.indicator Ω) W d C) :
    JointRecordResource n η C d A Ω := by
  have hs : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ =>
      lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hp := h.component_subnormalized.mono (fun _ hΛ => hΛ.1)
  have ht := h.component_subnormalized.mono (fun _ hΛ => hΛ.2)
  have hjp := gaussianEveJoint_positive n hs hp
  refine ⟨W, σ, mixedReference n η bobVariance σ,
    h.witness_integrable, h.witness_positive, h.witness_mass,
    h.error_integrable, h.error_le, h.component_measurable,
    h.component_subnormalized, fun _ => rfl, ?_,
    h.reference_integrable, h.reference_positive,
    gaussianReference_total_trace n actual_covariance_measurable.2.1 hs
      h.component_measurable hp ht, h.reference_mass, ?_⟩
  · filter_upwards [h.reference_fiber_integrable, ae_swap_fibers hjp] with y hy hpy
    exact ⟨hy, densityIntegral_eq_bochner hy hpy⟩
  · filter_upwards [h.witness_integrable.prod_left_ae,
      ae_swap_fibers h.witness_positive, h.marginal_le] with y hy hpy hd
    exact ⟨hy, by rwa [densityIntegral_eq_bochner hy hpy] at hd⟩

/-- The already constructed joint-field reduction discharges the optical
output interface. This adapter introduces no new optical or Fubini premise. -/
theorem subnormalResource_to_optical {n cutoff : ℕ} {η b d : ℝ}
    [IsProbabilityMeasure (normalizedMeasure n η)] (hη1 : η < 1)
    {A : Set (Records n)}
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)}
    (h : SubnormalResourceConclusion n cutoff η b d A bobVariance ρ) :
    ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
      V035Parallel.Optical.FullRecordProperties n (normalizedMeasure n η)
        bobVariance σ (acceptedDensity n A ρ) W d
          (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b) := by
  obtain ⟨W, σ, hi, hp, hm, hei, he, hσ, hσn, hd⟩ := h
  have hs : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ =>
      lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hσp := hσn.mono (fun _ hΛ => hΛ.1)
  have hσt := hσn.mono (fun _ hΛ => hΛ.2)
  have hj := gaussianEveJoint_integrable_subnormal n actual_covariance_measurable.2.1
    hs hσ hσp hσt
  exact ⟨W, σ,
    { witness_integrable := hi
      witness_positive := hp
      witness_mass := hm
      error_integrable := hei
      error_le := he
      component_measurable := hσ
      component_subnormalized := hσn
      reference_fiber_integrable := hj.prod_left_ae
      reference_integrable := gaussianEveReference_integrable_subnormal n
        actual_covariance_measurable.2.1 hs hσ hσp hσt
      reference_positive := gaussianEveReference_positive_subnormal n
        actual_covariance_measurable.2.1 hs hσ hσp hσt
      reference_mass := gaussianReference_total_trace_le_one n
        actual_covariance_measurable.2.1 hs hσ hσp hσt
      marginal_le := hd }⟩

open CVQKD.Parallel.Probability

/-- Construct the optical handoff's full output interface for every block
CPTP attack. The contributed Gaussian pointwise error is used through the
actual joint-field certificate, followed by coherent synthesis, projected
recovery and inverse rotation of both original records. No certificate,
resource approximation or representative/Fubini assumption is a premise. -/
theorem normalized_fullRecordProperties
    {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
    (P : Protocol n m r q V)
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
    ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
      V035Parallel.Optical.FullRecordProperties n (normalizedMeasure n η)
        bobVariance σ
        (P.data.toKernel.test.event.indicator (CVQKD.Channels.mixedPMDensity n sourceParameter attack))
        W (CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u)
          ((2 : ℝ) ^ (n * chiBar + CVQKD.Batched.deltaFin n cutoff η t)) := by
  have : Nontrivial E := eve_nontrivial_of_attack n sourceParameter attack
  let := normalizedMeasure_probability n P.data.toKernel.four_le_n hη0 hη1
  let cert := normalizedAmplitudeCertificates P η hη0 hη1 t u chiBar ht hu hun
    reference href kappaH c hkappaH hc hround hcap
  let ρ := mixedTraceState n sourceParameter attack
  have hρ : Positive ρ := mixedTraceState_positive n sourceParameter attack
  have hρeq : ofPositive (toTC ρ) hρ = ρ := by
    apply operator_injective
    rfl
  have result := arbitraryProjectedReduction_sharp n P.data.toKernel.four_le_n cutoff η
    hη0 hη1 herr P.data.toKernel.test.event P.data.toKernel.test.measurable_event
    P.data.toKernel.test.invariant P.data.toKernel.test.radius
    P.data.toKernel.test.radius_pos P.data.toKernel.test.energy_bound
    (CVQKD.HolevoScore.componentError t u) (exponent n chiBar t) cert
    (toTC ρ) hρ (mixedTraceState_trace n sourceParameter attack).le
  change SubnormalResourceConclusion n cutoff η (exponent n chiBar t)
    (CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u)
    P.data.toKernel.test.event bobVariance (ofPositive (toTC ρ) hρ) at result
  rw [hρeq] at result
  have optical := subnormalResource_to_optical hη1 result
  rw [resourceCoefficient_eq n cutoff η t chiBar
    (deFinettiCoefficient_pos n P.data.toKernel.four_le_n cutoff hη0 hη1 herr)] at optical
  simpa only [ρ, acceptedDensity, mixedTraceState_density] using optical

end CVQKD.V035

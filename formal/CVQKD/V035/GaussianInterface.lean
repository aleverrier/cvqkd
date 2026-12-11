import CVQKD.V035.Protocol
import CVQKD.HolevoScore.NormalizedConcentration
import CVQKD.HolevoScore.NormalizedRounding
import CVQKD.V035Parallel.Gaussian.HolevoAnalysis
import CVQKD.V035Parallel.Gaussian.PhysicalDomain
import CVQKD.V035Parallel.Gaussian.ComponentError

/-! Integration of the independently supplied Gaussian proofs with the existing
normalized protocol. The certificate uses the same selected amplitude, original
Eve marginal, Gaussian width and acceptance event as the optical reduction.
Its analytic fields are constructed; none is a caller-supplied certificate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035
open CVQKD.HolevoScore CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation
  CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification
  CVQKD.Amplitude CVQKD.SecondSimplification JointHolevoPilot

/-- The retained multiplier and weighted PSD rounding discharge the optical
component Holevo premise on the original complex covariance family. -/
theorem normalized_component_holevo_cap
    {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
    (P : Protocol n m r q V) (u chiBar : ℝ)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
    (kappaH c : ℝ) (hkappaH : 0 < kappaH)
    (hc : explicitIntercept reference ≤ c)
    (hround : ((P.data.score.scale kappaH).difference (explicitGradient reference)).psd)
    (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar)
    (Λ : ParameterMatrix) (_hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hg : componentParameters Λ ∈ P.data.score.region n u P.data.tau) :
    componentCovarianceHolevoBits Λ ≤ chiBar := by
  rw [← scalarHolevo_component]
  exact scaled_region_holevo_bound href P.data.score kappaH hkappaH
    c hc hround n u P.data.tau chiBar hcap hg

section Certificate
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  (P : Protocol n m r q V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
  (t u chiBar : ℝ) (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
  (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
  (kappaH c : ℝ) (hkappaH : 0 < kappaH) (hc : explicitIntercept reference ≤ c)
  (hround : ((P.data.score.scale kappaH).difference (explicitGradient reference)).psd)
  (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar)

/-- The actual Gaussian certificate consumed by `arbitraryProjectedReduction_sharp`.
The independent pointwise component estimate supplies its averaged error field.
Joint measurability, integrability and marginal domination retain their proved
optical construction; the Holevo premise is discharged above. -/
def normalizedAmplitudeCertificates :
    AmplitudeCertificates n η P.data.toKernel.test.event
      (HolevoScore.componentError t u) (exponent n chiBar t) :=
  { (HolevoScore.actualCertificates P.data.score P.data.score_psd P.data.score_nonzero
      n P.data.toKernel.four_le_n η hη0 hη1 t u chiBar ht hu hun
      P.data.A P.data.B P.data.tau
      (normalized_component_holevo_cap P u chiBar reference href kappaH c hkappaH hc hround hcap)) with
    component_error := CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_ae
      P.data.score P.data.score_psd P.data.score_nonzero n hη1
      t u P.data.A P.data.B P.data.tau ht hu hun }

theorem normalizedAmplitudeCertificates_witness :
    (normalizedAmplitudeCertificates P η hη0 hη1 t u chiBar ht hu hun reference href
      kappaH c hkappaH hc hround hcap).witness =
      HolevoScore.selectedAmplitude P.data.score n t u P.data.A P.data.B P.data.tau := rfl

theorem normalizedAmplitudeCertificates_reference :
    (normalizedAmplitudeCertificates P η hη0 hη1 t u chiBar ht hu hun reference href
      kappaH c hkappaH hc hround hcap).reference = eveMarginal n := rfl

theorem normalizedAmplitudeCertificates_width :
    (normalizedAmplitudeCertificates P η hη0 hη1 t u chiBar ht hu hun reference href
      kappaH c hkappaH hc hround hcap).width = bobVariance := rfl

/-- The certificate error holds at every admissible optical component, not only
almost everywhere under the parameter measure. Accepted amplitudes stay unnormalized. -/
theorem normalizedAmplitudeCertificates_error_pointwise
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (∫ z, ‖componentAmplitude n P.data.toKernel.test.event Λ z -
      (normalizedAmplitudeCertificates P η hη0 hη1 t u chiBar ht hu hun reference href
        kappaH c hkappaH hc hround hcap).witness Λ z‖ ^ 2 ∂recordMeasure n) ≤
      max (2 * Real.exp (-t)) (Real.exp (-u)) :=
  CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_pointwise
    P.data.score P.data.score_psd P.data.score_nonzero n
    t u P.data.A P.data.B P.data.tau ht hu hun Λ hΛ

end Certificate

/-- Exponential integrability and the conservative Gamma MGF for the literal
residual statistic under the actual, unconditioned optical law. -/
theorem residual_actual_mgf (a : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (θ : ℝ) (hθ : θ < 1) :
    Integrable (fun z : Records n => Real.exp (θ * ((n : ℝ) *
      residualStatistic n a δ z.1 z.2 / residualMean a δ (componentParameters Λ))))
      (actualRecordLaw n Λ) ∧
    mgf (fun z : Records n => (n : ℝ) * residualStatistic n a δ z.1 z.2 /
      residualMean a δ (componentParameters Λ)) (actualRecordLaw n Λ) θ ≤ ((1 - θ)⁻¹)^n := by
  have hne : 0 < (residualScore a δ).mA + (residualScore a δ).mB := by
    dsimp [residualScore]
    positivity
  have h := (residualScore a δ).actual_mgf_bound (residualScore_psd a hδ) hne n hn Λ hΛ θ hθ
  unfold Score.standardized at h
  simp_rw [empiricalGram_eq_reconciliation, residualScore_empirical, residualScore_value] at h
  exact h

/-- Exact equality with the existing optical acceptance event, including both
energy caps and the original complex residual statistic. -/
theorem residual_acceptance_eq (n : ℕ) (a : ℂ) (δ A B tau : ℝ) :
    (residualScore a δ).acceptance n A B tau =
      {z : Records n | ‖z.1‖^2/n ≤ A ∧ ‖z.2‖^2/n ≤ B ∧
        residualStatistic n a δ z.1 z.2 ≤ tau} := by
  ext z
  simp only [Score.acceptance, Set.mem_ofPred_eq, residualScore_empirical]
  rfl

/-- Exclusion from the score region bounds the literal accepted mass by exp(-u). -/
theorem residual_actual_false_acceptance (a : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (u A B tau : ℝ) (hu : 0 < u) (hun : u < (n : ℝ)/2)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ (residualScore a δ).region n u tau) :
    (actualRecordLaw n Λ).real
      {z : Records n | ‖z.1‖^2/n ≤ A ∧ ‖z.2‖^2/n ≤ B ∧
        residualStatistic n a δ z.1 z.2 ≤ tau} ≤ Real.exp (-u) := by
  rw [← residual_acceptance_eq]
  have hne : 0 < (residualScore a δ).mA + (residualScore a δ).mB := by
    dsimp [residualScore]
    positivity
  exact (residualScore a δ).actual_false_acceptance (residualScore_psd a hδ) hne
    n hu hun A B tau Λ hΛ hout

/-- The normalized grid is h/kappaH because the weighted threshold is rounded
once before the exact quotient. This identity includes the actual grid operator. -/
theorem normalizedGridThreshold_grid (h k μ factor margin : ℝ) :
    normalizedGridThreshold h k μ factor margin = gridCeil (h/k) (μ*factor+margin) := by
  have he : k*(μ*factor+margin)/h = (μ*factor+margin)/(h/k) := by
    rw [div_div_eq_mul_div, mul_comm]
  unfold normalizedGridThreshold gridCeil
  rw [he]
  ring

/-- Normalizing the reconstructed upper score preserves the rounded weighted test. -/
theorem normalized_rounded_upper_test_iff (M : Score) (hB : 0 < M.mB)
    (h : ℝ) (g : Fin 4 → ℝ) (q : Quantization) (A B factor a b r i ε : ℝ) :
    M.normalized.upper a b r i ε ≤ normalizedGridThreshold h M.mB
        (M.normalized.value g) factor (M.normalized.reconstructionAllowance q A B) ↔
      M.upper a b r i ε ≤ gridCeil h (M.value g*factor+M.reconstructionAllowance q A B) := by
  rw [M.normalized_value]
  change (M.rescale M.mB).upper a b r i ε ≤ normalizedGridThreshold h M.mB
    (M.value g / M.mB) factor ((M.rescale M.mB).reconstructionAllowance q A B) ↔ _
  rw [M.rescale_upper hB, M.rescale_reconstructionAllowance hB,
    normalizedGridThreshold_exact hB, div_le_div_iff_of_pos_right hB]

/-- The final Holevo-cap ceiling is identical in normalized and weighted units. -/
theorem rounded_holevo_cap_eq_weighted (h c tauWeighted κ : ℝ)
    {k : ℝ} (hk : 0 < k) :
    gridCeil h (c+k*(tauWeighted/k)/κ) = gridCeil h (c+tauWeighted/κ) := by
  rw [normalized_holevo_cap c k tauWeighted κ hk]

end CVQKD.V035

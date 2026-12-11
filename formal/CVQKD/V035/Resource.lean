import CVQKD.V035.ResourceReference
import CVQKD.HolevoScore.Security
import CVQKD.HolevoScore.MajorantGradient
import CVQKD.Batched.Theorem
import CVQKD.V035.Protocol
import CVQKD.V035.Channel

/-! The v0.35 full-record Gaussian-reference proposition.  A single pair of
fields W and sigma and its literal reference R supply every conclusion.
The optical construction is the existing coherent-amplitude, projected
recovery and inverse-record construction; no resource certificate is a premise
of the all-input or CPTP endpoints below. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification
  CVQKD.Components CVQKD.Amplitude CVQKD.SecondSimplification
  CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Integration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- All fields refer to the same full XY witness. Alice's record is integrated
out only in the last inequality. Both continuous fields use Lebesgue measure,
and the distance is the unhalved, integrated genuine trace norm. -/
def JointRecordResource (n : ℕ) (η C d : ℝ) (A : Set (Records n))
    (Ω : Records n → HermitianTC E) : Prop :=
  ∃ (W : Records n → HermitianTC E)
      (σ : ParameterMatrix → HermitianTC E)
      (R : Outcome n → HermitianTC E),
    Integrable W (recordMeasure n) ∧
    (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
    (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
    Integrable (fun z => ‖A.indicator Ω z - W z‖) (recordMeasure n) ∧
    (∫ z, ‖A.indicator Ω z - W z‖ ∂recordMeasure n) ≤ d ∧
    AEStronglyMeasurable σ (normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, Positive (σ Λ) ∧ realTrace (σ Λ) ≤ 1) ∧
    (∀ y, R y = densityIntegral
      (fun Λ => gaussianDensity n (bobVariance Λ) y • σ Λ) (normalizedMeasure n η)) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      Integrable (fun Λ => gaussianDensity n (bobVariance Λ) y • σ Λ)
        (normalizedMeasure n η) ∧
      R y = ∫ Λ, gaussianDensity n (bobVariance Λ) y • σ Λ ∂normalizedMeasure n η) ∧
    Integrable R (volume : Measure (Outcome n)) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (R y)) ∧
    (∫ y, realTrace (R y) ∂(volume : Measure (Outcome n))) =
      ∫ Λ, realTrace (σ Λ) ∂normalizedMeasure n η ∧
    (∫ y, realTrace (R y) ∂(volume : Measure (Outcome n))) ≤ 1 ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      Integrable (fun x => W (x,y)) (volume : Measure (Outcome n)) ∧
      operator (∫ x, W (x,y) ∂volume) ≤ C • operator (R y))

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  (P : CVQKD.HolevoScore.Protocol n m r q V) [Nontrivial E]

/-- Every subnormalised optical input has one full-record auxiliary state
with the literal v0.35 error. No finite-support hypothesis, Gaussian-mixture assumption,
recovery channel, or amplitude certificate is supplied by the caller. -/
theorem actual_joint_record_resource
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.score.region n u P.tau →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E))
    (hρ : Positive ρ) (htrace : realTrace ρ ≤ 1) :
    JointRecordResource n η
      (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t)
      (CVQKD.Batched.epsilonRed n cutoff η P.A P.B t u)
      P.toKernel.test.event (rawDensity n ρ) := by
  let := normalizedMeasure_probability n P.toKernel.four_le_n hη0 hη1
  have hρeq : ofPositive (toTC ρ) hρ = ρ := by
    apply operator_injective
    rfl
  have hresource := CVQKD.HolevoScore.actual_score_continuous_resource P
    cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi (toTC ρ) hρ htrace
  rw [hρeq] at hresource
  obtain ⟨W, σ, hi, hp, hm, hei, he, hσ, hσn, hd⟩ := hresource
  have hσ0 := hσn.mono (fun _ h => h.1)
  have hσ1 := hσn.mono (fun _ h => h.2)
  have hwidth : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ =>
      lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hj := gaussianEveJoint_integrable_subnormal n actual_covariance_measurable.2.1
    hwidth hσ hσ0 hσ1
  have hjp := gaussianEveJoint_positive n hwidth hσ0
  refine ⟨W, σ, mixedReference n η bobVariance σ,
    hi, hp, hm, hei, ?_, hσ, hσn, fun _ => rfl, ?_,
    gaussianEveReference_integrable_subnormal n actual_covariance_measurable.2.1 hwidth hσ hσ0 hσ1,
    gaussianEveReference_positive_subnormal n actual_covariance_measurable.2.1 hwidth hσ hσ0 hσ1,
    gaussianReference_total_trace n actual_covariance_measurable.2.1 hwidth hσ hσ0 hσ1,
    gaussianReference_total_trace_le_one n actual_covariance_measurable.2.1 hwidth hσ hσ0 hσ1,
    ?_⟩
  · exact he
  · filter_upwards [hj.prod_left_ae, ae_swap_fibers hjp] with y hy hpy
    exact ⟨hy, densityIntegral_eq_bochner hy hpy⟩
  · filter_upwards [hi.prod_left_ae, ae_swap_fibers hp, hd] with y hy hpy hdy
    exact ⟨hy, by rwa [densityIntegral_eq_bochner hy hpy] at hdy⟩

omit [Nontrivial E] in
/-- Arbitrary whole-block CPTP attacks, including mixed infinite-rank output,
give the full v0.35 resource on the protocol's original X,Y records and Eve.
The source is the actual trace-norm limit; its record identity is proved. -/
theorem cptp_joint_record_resource
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ P.score.region n u P.tau →
        componentCovarianceHolevoBits Λ ≤ chiBar) :
    JointRecordResource n η
      (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t)
      (CVQKD.Batched.epsilonRed n cutoff η P.A P.B t u)
      P.toKernel.test.event (CVQKD.Channels.mixedPMDensity n sourceParameter attack) := by
  have : Nontrivial E := eve_nontrivial_of_attack n sourceParameter attack
  have h := actual_joint_record_resource P cutoff η hη0 hη1 herr t u chiBar ht hu hun hchi
    (mixedTraceState n sourceParameter attack)
    (mixedTraceState_positive n sourceParameter attack)
    (mixedTraceState_trace n sourceParameter attack).le
  simpa only [mixedTraceState_density] using h

omit [Nontrivial E] in
/-- The affine-score assumptions of the paper discharge the component Holevo
cap; all analytic concentration and coherent-recovery obligations are proved. -/
theorem cptp_joint_record_resource_of_affine
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar c : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hglobal : ∀ g ∈ physicalParameters,
      JointHolevoPilot.scalarHolevo g ≤ c + P.score.value g)
    (hcap : c + P.tau / kappaMinus n u ≤ chiBar) :
    JointRecordResource n η
      (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t)
      (CVQKD.Batched.epsilonRed n cutoff η P.A P.B t u)
      P.toKernel.test.event (CVQKD.Channels.mixedPMDensity n sourceParameter attack) := by
  apply cptp_joint_record_resource P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun
  intro Λ _hΛ hg
  rw [← JointHolevoPilot.scalarHolevo_component]
  exact ((hglobal _ hg.1).trans (add_le_add_right hg.2 c)).trans hcap

omit [Nontrivial E] in
/-- Rounded tangents discharge the global affine analytic premise as well.
The only remaining scalar conditions are the explicit protocol parameters,
strict physical reference, PSD rounding, and the selected numerical cap. -/
theorem cptp_joint_record_resource_of_rounded_tangent
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : CVQKD.HolevoScore.StrictPhysical reference) (c : ℝ)
    (hc : CVQKD.HolevoScore.explicitIntercept reference ≤ c)
    (hround : (P.score.difference (CVQKD.HolevoScore.explicitGradient reference)).psd)
    (hcap : c + P.tau / kappaMinus n u ≤ chiBar) :
    JointRecordResource n η
      (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t)
      (CVQKD.Batched.epsilonRed n cutoff η P.A P.B t u)
      P.toKernel.test.event (CVQKD.Channels.mixedPMDensity n sourceParameter attack) := by
  apply cptp_joint_record_resource_of_affine P sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar c ht hu hun ?_ hcap
  intro g hg
  exact CVQKD.HolevoScore.rounded_explicit_global_affine_majorant href P.score c hc hround hg

/-- Exact conversion to the displayed v0.35 exponent b = n chiBar + deltaFin. -/
theorem resourceCoefficient_eq (n cutoff : ℕ) (η t chiBar : ℝ)
    (hc : 0 < deFinettiCoefficient n cutoff η) :
    deFinettiCoefficient n cutoff η * (2 : ℝ) ^ exponent n chiBar t =
      (2 : ℝ) ^ (n*chiBar + CVQKD.Batched.deltaFin n cutoff η t) := by
  apply Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.logb_mul hc.ne' (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)]
  unfold exponent CVQKD.Batched.deltaFin
  ring

omit [Nontrivial E] in
/-- The literal normalized test of v0.35, with its separate positive Holevo
multiplier and a constructed rounded tangent bound. -/
theorem normalized_joint_record_resource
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
    JointRecordResource n η
      ((2 : ℝ) ^ (n*chiBar + CVQKD.Batched.deltaFin n cutoff η t))
      (CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u)
      P.data.toKernel.test.event (CVQKD.Channels.mixedPMDensity n sourceParameter attack) := by
  rw [← resourceCoefficient_eq n cutoff η t chiBar
    (deFinettiCoefficient_pos n P.data.toKernel.four_le_n cutoff hη0 hη1 herr)]
  apply cptp_joint_record_resource P.data sourceParameter attack cutoff η hη0 hη1 herr
    t u chiBar ht hu hun
  intro Λ _hΛ hg
  rw [← JointHolevoPilot.scalarHolevo_component]
  exact CVQKD.HolevoScore.scaled_region_holevo_bound href P.data.score kappaH hkappaH
    c hc hround n u P.data.tau chiBar hcap hg

end CVQKD.V035

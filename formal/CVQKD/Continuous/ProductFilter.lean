import CVQKD.Continuous.StateIntegrals
import CVQKD.Continuous.MeasurableSpace
import CVQKD.Finite.Disturbance

set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ComplexOrder MatrixOrder CVQKD.Continuous
open MeasureTheory Filter Matrix
namespace CVQKD.Continuous
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Positive matrices retain their actual trace under the trace-norm convention. -/
theorem traceNorm_of_nonneg (A : HermitianMat n ℂ) (hA : 0 ≤ A) :
    A.mat.traceNorm = A.trace := by
  simpa [HermitianMat.trace_eq_re_trace] using
    congrArg Complex.re (HermitianMat.zero_le_iff.mp hA).traceNorm_eq_trace

section OperatorBounds
open scoped Matrix.Norms.L2Operator

/-- A bounded matrix filter controls trace by its squared operator norm. -/
theorem filter_trace_le_norm_sq (A : HermitianMat n ℂ) (hA : 0 ≤ A)
    (L : Matrix n n ℂ) : (A.conj L).trace ≤ ‖L‖ ^ 2 * A.trace := by
  rw [← traceNorm_of_nonneg _ (A.conj_nonneg L hA), HermitianMat.conj_apply_mat]
  calc
    (L * A.mat * L.conjTranspose).traceNorm ≤ (L * A.mat).traceNorm * ‖L.conjTranspose‖ :=
      Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ (‖L‖ * A.mat.traceNorm) * ‖L.conjTranspose‖ :=
      mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _) (norm_nonneg _)
    _ = ‖L‖ ^ 2 * A.trace := by
      rw [Matrix.l2_opNorm_conjTranspose, traceNorm_of_nonneg _ hA]
      ring

/-- Contractivity decreases the trace of every positive matrix, regardless of its mass. -/
theorem filter_trace_le (A : HermitianMat n ℂ) (hA : 0 ≤ A)
    (L : Matrix n n ℂ) (hL : star L * L ≤ 1) : (A.conj L).trace ≤ A.trace := by
  simpa [HermitianMat.conj_apply_mat, HermitianMat.trace_eq_re_trace,
    Matrix.star_eq_conjTranspose] using
    CVQKD.Finite.filter_trace_le (HermitianMat.zero_le_iff.mp hA) hL

/-- The error filter has norm at most two; this is an integrability estimate,
not a dimension-dependent disturbance constant. -/
theorem one_sub_norm_le_two (L : Matrix n n ℂ) (hL : star L * L ≤ 1) :
    ‖1 - L‖ ≤ 2 := by
  have hnorm := CVQKD.Finite.opNorm_le_one_of_star_mul_le_one hL
  calc
    ‖1 - L‖ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖L‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add ((CStarAlgebra.norm_le_one_iff_of_nonneg (1 : Matrix n n ℂ)).mpr le_rfl) hnorm
    _ = 2 := by norm_num

/-- Pointwise integrability majorant for the quadratic error. -/
theorem error_trace_le_four (A : HermitianMat n ℂ) (hA : 0 ≤ A)
    (L : Matrix n n ℂ) (hL : star L * L ≤ 1) :
    (A.conj (1 - L)).trace ≤ 4 * A.trace := by
  have hbound := one_sub_norm_le_two L hL
  calc
    (A.conj (1 - L)).trace ≤ ‖1 - L‖ ^ 2 * A.trace := filter_trace_le_norm_sq _ hA _
    _ ≤ 2 ^ 2 * A.trace :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbound 2)
        (HermitianMat.trace_nonneg hA)
    _ = 4 * A.trace := by norm_num

end OperatorBounds

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- A measurable filter field preserves integrability when its positive output
trace is bounded by a constant times the original mass density. -/
theorem integrable_filter_field {ω : Z → HermitianMat n ℂ}
    {L : Z → Matrix n n ℂ} {K : ℝ}
    (hω : Integrable ω μ) (hω0 : 0 ≤ᵐ[μ] ω)
    (hLmeas : AEStronglyMeasurable L μ)
    (htrace : ∀ᵐ z ∂μ, ((ω z).conj (L z)).trace ≤ K * (ω z).trace) :
    Integrable (fun z => (ω z).conj (L z)) μ := by
  have hpair := hLmeas.prodMk hω.aestronglyMeasurable
  have hmeas0 := (continuous_filter (n := n)).comp_aestronglyMeasurable hpair
  have hmeas : AEStronglyMeasurable (fun z => (ω z).conj (L z)) μ := by
    convert! hmeas0 using 1
  apply ((integrable_trace hω).const_mul K).mono' hmeas
  filter_upwards [hω0, htrace] with z hz htr
  calc
    ‖(ω z).conj (L z)‖ ≤ ((ω z).conj (L z)).mat.traceNorm := norm_le_traceNorm _
    _ = ((ω z).conj (L z)).trace := traceNorm_of_nonneg _ ((ω z).conj_nonneg (L z) hz)
    _ ≤ K * (ω z).trace := htr

/-- A contraction field gives a positive integrable filtered field and decreases
its density's trace almost everywhere. -/
theorem contraction_field_properties {ω : Z → HermitianMat n ℂ}
    {L : Z → Matrix n n ℂ}
    (hω : Integrable ω μ) (hω0 : 0 ≤ᵐ[μ] ω)
    (hLmeas : AEStronglyMeasurable L μ) (hL : ∀ᵐ z ∂μ, star (L z) * L z ≤ 1) :
    Integrable (fun z => (ω z).conj (L z)) μ ∧
    (∀ᵐ z ∂μ, 0 ≤ (ω z).conj (L z)) ∧
    (∀ᵐ z ∂μ, ((ω z).conj (L z)).trace ≤ (ω z).trace) := by
  refine ⟨integrable_filter_field hω hω0 hLmeas (K := 1) ?_, ?_, ?_⟩
  · filter_upwards [hω0, hL] with z hz hLz
    simpa only [one_mul] using filter_trace_le _ hz _ hLz
  · filter_upwards [hω0] with z hz
    exact (ω z).conj_nonneg (L z) hz
  · filter_upwards [hω0, hL] with z hz hLz
    exact filter_trace_le _ hz _ hLz

/-- The positive quadratic error density is integrable, with a bound by four
times the original mass density. -/
theorem error_field_properties {ω : Z → HermitianMat n ℂ}
    {L : Z → Matrix n n ℂ}
    (hω : Integrable ω μ) (hω0 : 0 ≤ᵐ[μ] ω)
    (hLmeas : AEStronglyMeasurable L μ) (hL : ∀ᵐ z ∂μ, star (L z) * L z ≤ 1) :
    Integrable (fun z => ((ω z).conj (1 - L z)).trace) μ ∧
    (∀ᵐ z ∂μ, 0 ≤ ((ω z).conj (1 - L z)).trace) ∧
    (∀ᵐ z ∂μ, ((ω z).conj (1 - L z)).trace ≤ 4 * (ω z).trace) := by
  have hdiff : AEStronglyMeasurable (fun z => 1 - L z) μ :=
    aestronglyMeasurable_const.sub hLmeas
  have htracebound : ∀ᵐ z ∂μ,
      ((ω z).conj (1 - L z)).trace ≤ 4 * (ω z).trace := by
    filter_upwards [hω0, hL] with z hz hLz
    exact error_trace_le_four _ hz _ hLz
  refine ⟨integrable_trace (integrable_filter_field hω hω0 hdiff htracebound), ?_, htracebound⟩
  filter_upwards [hω0] with z hz
  exact HermitianMat.trace_nonneg ((ω z).conj_nonneg _ hz)

/-- The actual trace-norm disturbance is integrable. The crude factor two
only supplies an integrable majorant; the sharp bound is proved separately by
integrated Cauchy–Schwarz. -/
theorem integrable_disturbance_field {ω : Z → HermitianMat n ℂ}
    {L : Z → Matrix n n ℂ}
    (hω : Integrable ω μ) (hω0 : 0 ≤ᵐ[μ] ω)
    (hLmeas : AEStronglyMeasurable L μ) (hL : ∀ᵐ z ∂μ, star (L z) * L z ≤ 1) :
    Integrable (fun z => ((ω z) - (ω z).conj (L z)).mat.traceNorm) μ := by
  obtain ⟨hfiltered, hf0, hftrace⟩ := contraction_field_properties hω hω0 hLmeas hL
  have hmeas := continuous_traceNorm.comp_aestronglyMeasurable
    (hω.aestronglyMeasurable.sub hfiltered.aestronglyMeasurable)
  apply ((integrable_trace hω).const_mul 2).mono' hmeas
  filter_upwards [hω0, hf0, hftrace] with z hz hfiltered0 htrace
  rw [Real.norm_of_nonneg (Matrix.traceNorm_nonneg _)]
  change ((ω z).mat - ((ω z).conj (L z)).mat).traceNorm ≤ _
  calc
    ((ω z).mat - ((ω z).conj (L z)).mat).traceNorm ≤
        (ω z).mat.traceNorm + ((ω z).conj (L z)).mat.traceNorm := by
      simpa only [sub_eq_add_neg, Matrix.traceNorm_neg] using
        Matrix.traceNorm_add_le (ω z).mat (-((ω z).conj (L z)).mat)
    _ = (ω z).trace + ((ω z).conj (L z)).trace := by
      rw [traceNorm_of_nonneg _ hz, traceNorm_of_nonneg _ hfiltered0]
    _ ≤ (ω z).trace + (ω z).trace := add_le_add le_rfl htrace
    _ = 2 * (ω z).trace := by ring

/-- Total filtered mass cannot increase. -/
theorem integral_filter_trace_le {ω : Z → HermitianMat n ℂ}
    {L : Z → Matrix n n ℂ}
    (hω : Integrable ω μ) (hω0 : 0 ≤ᵐ[μ] ω)
    (hLmeas : AEStronglyMeasurable L μ) (hL : ∀ᵐ z ∂μ, star (L z) * L z ≤ 1) :
    (∫ z, ((ω z).conj (L z)).trace ∂μ) ≤ ∫ z, (ω z).trace ∂μ := by
  obtain ⟨hfiltered, _, htrace⟩ := contraction_field_properties hω hω0 hLmeas hL
  exact integral_mono_ae (integrable_trace hfiltered) (integrable_trace hω) htrace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {ν : Measure Y} [SFinite μX] [SFinite ν]

omit [SFinite μX] [SFinite ν] in
/-- A filter depending only on the retained classical record acts measurably
on the full joint density, preserves positivity, and decreases local trace. -/
theorem product_contraction_properties {ω : X × Y → HermitianMat n ℂ}
    {L : Y → Matrix n n ℂ}
    (hω : Integrable ω (μX.prod ν)) (hω0 : 0 ≤ᵐ[μX.prod ν] ω)
    (hLmeas : AEStronglyMeasurable L ν) (hL : ∀ᵐ y ∂ν, star (L y) * L y ≤ 1) :
    Integrable (fun z => (ω z).conj (L z.2)) (μX.prod ν) ∧
    (∀ᵐ z ∂μX.prod ν, 0 ≤ (ω z).conj (L z.2)) ∧
    (∀ᵐ z ∂μX.prod ν, ((ω z).conj (L z.2)).trace ≤ (ω z).trace) :=
  contraction_field_properties hω hω0 hLmeas.comp_snd
    (Measure.quasiMeasurePreserving_snd.ae hL)

omit [SFinite μX] [SFinite ν] in
/-- The quadratic error on a joint density is integrable and nonnegative. -/
theorem product_error_properties {ω : X × Y → HermitianMat n ℂ}
    {L : Y → Matrix n n ℂ}
    (hω : Integrable ω (μX.prod ν)) (hω0 : 0 ≤ᵐ[μX.prod ν] ω)
    (hLmeas : AEStronglyMeasurable L ν) (hL : ∀ᵐ y ∂ν, star (L y) * L y ≤ 1) :
    Integrable (fun z => ((ω z).conj (1 - L z.2)).trace) (μX.prod ν) ∧
    (∀ᵐ z ∂μX.prod ν, 0 ≤ ((ω z).conj (1 - L z.2)).trace) ∧
    (∀ᵐ z ∂μX.prod ν, ((ω z).conj (1 - L z.2)).trace ≤ 4 * (ω z).trace) :=
  error_field_properties hω hω0 hLmeas.comp_snd
    (Measure.quasiMeasurePreserving_snd.ae hL)

/-- Marginalisation commutes with a filter constant on each fiber. -/
theorem filter_marginal_eq {ω : X × Y → HermitianMat n ℂ}
    (hω : Integrable ω (μX.prod ν)) (L : Y → Matrix n n ℂ) :
    ∀ᵐ y ∂ν, (∫ x, (ω (x, y)).conj (L y) ∂μX) =
      (∫ x, ω (x, y) ∂μX).conj (L y) := by
  filter_upwards [hω.prod_left_ae] with y hy
  exact (filter_integral hy (L y)).symm

/-- The fiber integral of the error density is exactly the filtered marginal
trace; this equality does not require a pointwise mass bound. -/
theorem error_marginal_eq {ω : X × Y → HermitianMat n ℂ}
    (hω : Integrable ω (μX.prod ν)) (L : Y → Matrix n n ℂ) :
    ∀ᵐ y ∂ν, (∫ x, ((ω (x, y)).conj (1 - L y)).trace ∂μX) =
      ((∫ x, ω (x, y) ∂μX).conj (1 - L y)).trace := by
  filter_upwards [hω.prod_left_ae] with y hy
  rw [filter_integral hy (1 - L y)]
  exact (trace_integral ((filterCLM (1 - L y)).integrable_comp hy)).symm

end CVQKD.Continuous

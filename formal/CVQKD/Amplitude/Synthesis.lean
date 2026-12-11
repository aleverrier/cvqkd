import CVQKD.Amplitude.Fields
import CVQKD.Operator.PositiveMixture
import CVQKD.Parallel.Reconciliation.PrehashIntegral

/-! Coherent synthesis of explicitly aligned Hilbert fields. The common
exceptional set consists of square-integrable fibers; operator order is then
proved for every vector on each such fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

omit [CompleteSpace H] in
theorem integrable_coefficient_smul {a : X → ℂ} {f : X → H}
    (ha : MemLp a 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun x => a x • f x) μ := by
  apply (ha.norm.integrable_mul hf.norm).mono' (ha.1.smul hf.1)
  exact Eventually.of_forall (fun x => (norm_smul (a x) (f x)).le)

omit [CompleteSpace H] in
theorem norm_integral_coefficient_sq_le {a : X → ℂ} {f : X → H}
    (ha : MemLp a 2 μ) (hf : MemLp f 2 μ) :
    ‖∫ x, a x • f x ∂μ‖ ^ 2 ≤
      (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have ha2 := (memLp_two_iff_integrable_sq_norm ha.1).mp ha
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  obtain ⟨_, hcs⟩ := CVQKD.Continuous.integrated_sqrt_mul_le ha2 hf2
    (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall (fun _ => sq_nonneg _))
  simp only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
  have hn := norm_integral_le_integral_norm (fun x => a x • f x) (μ := μ)
  simp only [norm_smul] at hn
  have hA : 0 ≤ ∫ x, ‖a x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hF : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ (Real.sqrt (∫ x, ‖a x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hn.trans hcs) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hF]

def synthesis (a : X → ℂ) (f : X × Y → H) (μ : Measure X) (y : Y) : H :=
  ∫ x, a x • f (x,y) ∂μ

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem memLp_fiber_right [SFinite μ] [SFinite ν] {f : X × Y → H}
    (hf : MemLp f 2 (μ.prod ν)) : ∀ᵐ y ∂ν, MemLp (fun x => f (x,y)) 2 μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  filter_upwards [hf.1.prodMk_right, hi.prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

omit [CompleteSpace H] in
theorem synthesis_memLp_energy [SFinite μ] [SFinite ν]
    {a : X → ℂ} {f : X × Y → H} (ha : MemLp a 2 μ) (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (synthesis a f μ) 2 ν ∧
      (∫ y, ‖synthesis a f μ y‖ ^ 2 ∂ν) ≤
        (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ z, ‖f z‖ ^ 2 ∂μ.prod ν) := by
  have hm : AEStronglyMeasurable (synthesis a f μ) ν :=
    (ha.1.comp_fst.smul hf.1).prod_swap.integral_prod_right'
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have hb : ∀ᵐ y ∂ν, ‖synthesis a f μ y‖ ^ 2 ≤
      (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖f (x,y)‖ ^ 2 ∂μ) := by
    filter_upwards [memLp_fiber_right hf] with y hy
    exact norm_integral_coefficient_sq_le ha hy
  have hboundi := hi.integral_prod_right.const_mul (∫ x, ‖a x‖ ^ 2 ∂μ)
  have hsi := hboundi.mono_nonneg (hm.norm.pow 2)
    (Eventually.of_forall (fun _ => sq_nonneg _)) hb
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hsi, ?_⟩
  calc
    _ ≤ ∫ y, (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖f (x,y)‖ ^ 2 ∂μ) ∂ν :=
      integral_mono_ae hsi hboundi hb
    _ = _ := by rw [integral_const_mul, ← integral_prod_symm _ hi]

omit [CompleteSpace H] in
theorem synthesis_sub_ae [SFinite μ] [SFinite ν]
    {a : X → ℂ} {f g : X × Y → H} (ha : MemLp a 2 μ)
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν)) :
    synthesis a (f-g) μ =ᵐ[ν] synthesis a f μ - synthesis a g μ := by
  filter_upwards [memLp_fiber_right hf, memLp_fiber_right hg] with y hfy hgy
  change (∫ x, a x • (f (x,y) - g (x,y)) ∂μ) = _
  simp only [smul_sub]
  exact integral_sub (integrable_coefficient_smul ha hfy) (integrable_coefficient_smul ha hgy)

/-- Scalar Cauchy–Schwarz in every direction gives ambient operator order.
This is one statement for the entire operator, without vector-dependent null sets. -/
theorem synthesis_operator_le [SeparableSpace H] {a : X → ℂ} {f : X → H}
    (ha : MemLp a 2 μ) (hf : MemLp f 2 μ) :
    operator (rankOneHermitian (∫ x, a x • f x ∂μ)) ≤
      (∫ x, ‖a x‖ ^ 2 ∂μ) • operator (densityIntegral (fun x => rankOneHermitian (f x)) μ) := by
  have hi := integrable_rankOne_field hf
  have hp : ∀ᵐ x ∂μ, Positive (rankOneHermitian (f x)) :=
    Eventually.of_forall (fun _ => rankOneHermitian_positive _)
  rw [densityIntegral_operator hi hp, ContinuousLinearMap.le_def]
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have hui : MemLp (fun x => inner ℂ u (f x)) 2 μ :=
    hf.const_inner u
  have hs := norm_integral_coefficient_sq_le ha hui
  have he : (∫ x, a x • inner ℂ u (f x) ∂μ) = inner ℂ u (∫ x, a x • f x ∂μ) := by
    rw [← integral_inner (𝕜 := ℂ) (integrable_coefficient_smul ha hf)]
    simp only [inner_smul_right, smul_eq_mul]
  rw [he] at hs
  have hdiag := CVQKD.Operator.complex_diagonal_rankOne_integral (ambient_integrable hi) u
  have hD : inner ℂ u (((∫ x, ‖a x‖ ^ 2 ∂μ) •
      ambientIntegral (fun x => rankOneHermitian (f x)) μ -
      operator (rankOneHermitian (∫ x, a x • f x ∂μ))) u) =
      (((∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖inner ℂ u (f x)‖ ^ 2 ∂μ) -
        ‖inner ℂ u (∫ x, a x • f x ∂μ)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ambientIntegral, rankOneHermitian_operator]
    rw [sub_apply, smul_apply, inner_sub_right,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, hdiag,
      InnerProductSpace.inner_right_rankOne_apply,
      ← inner_conj_symm (∫ x, a x • f x ∂μ) u, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hD' := congrArg (starRingEnd ℂ) hD
  rw [inner_conj_symm, Complex.conj_ofReal] at hD'
  rw [hD']
  exact ⟨rfl, sub_nonneg.mpr hs⟩

end CVQKD.Amplitude

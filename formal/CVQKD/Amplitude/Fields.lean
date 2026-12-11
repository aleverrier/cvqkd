import CVQKD.Parallel.ClippingAssembly.Gentle
import CVQKD.VirtualSymmetry.CanonicalComparisonBase
import CVQKD.Continuous.IntegratedBound

/-! Hilbert-vector fields, global radial correction and the unhalved
rank-one distance. No completeness of a trace-class subtype is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {μ : Measure X}

/-- Moving an exterior point of a ray onto the unit sphere cannot increase
its distance from any point of the closed unit ball. -/
theorem unitBall_ray_sq (v e : H) (hv : ‖v‖ ≤ 1) (he : ‖e‖ = 1)
    (R : ℝ) (hR : 1 ≤ R) : ‖v - e‖ ^ 2 ≤ ‖v - R • e‖ ^ 2 := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hi : inner ℝ v e ≤ 1 := by
    have h : inner ℝ v e ≤ ‖v‖ * ‖e‖ := re_inner_le_norm (𝕜 := ℝ) v e
    simpa only [he, mul_one] using h.trans (by simpa only [he, mul_one] using hv)
  have hR0 : 0 ≤ R := by linarith
  rw [norm_sub_sq (𝕜 := ℝ), norm_sub_sq (𝕜 := ℝ)]
  simp only [he, one_pow, norm_smul, Real.norm_of_nonneg hR0,
    mul_one, inner_smul_right, RCLike.re_to_real]
  nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R + 1 - 2 * inner ℝ v e by linarith)]

theorem radial_norm_le_one (w : H) : ‖(max 1 ‖w‖)⁻¹ • w‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_inv_mul]
  exact (div_le_one hpos).mpr (le_max_right _ _)

/-- One global scalar, not pointwise normalization of the field. -/
theorem radial_sq_distance_le (v w : H) (hv : ‖v‖ ≤ 1) :
    ‖v - (max 1 ‖w‖)⁻¹ • w‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
  by_cases hw : ‖w‖ ≤ 1
  · simp only [max_eq_left hw, inv_one, one_smul, le_refl]
  have hpos : 0 < ‖w‖ := by linarith
  let e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hwe : ‖w‖ • e = w := by simp only [e, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  simpa only [max_eq_right (le_of_not_ge hw), hwe] using
    unitBall_ray_sq v e hv he ‖w‖ (le_of_not_ge hw)

/-- Exact scalar integral interpretation of the existing Hilbert L² norm. -/
theorem toL2_norm_sq {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f))]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

def fieldScale (f : X → H) (μ : Measure X) : ℝ :=
  (max 1 (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)))⁻¹

omit [InnerProductSpace ℂ H] in
theorem fieldScale_nonneg (f : X → H) : 0 ≤ fieldScale f μ := by
  unfold fieldScale
  exact inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _))

omit [InnerProductSpace ℂ H] in
theorem fieldScale_le_one (f : X → H) : fieldScale f μ ≤ 1 := by
  unfold fieldScale
  exact inv_le_one_of_one_le₀ (le_max_left _ _)

theorem fieldScale_eq {f : X → H} (hf : MemLp f 2 μ) :
    fieldScale f μ = (max 1 ‖hf.toLp f‖)⁻¹ := by
  rw [fieldScale, ← toL2_norm_sq hf, Real.sqrt_sq (norm_nonneg _)]

/-- Scalar rescaling attains subnormalised mass and cannot increase the
integrated squared error to an actual field of mass at most one. -/
theorem field_radial_properties {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hvm : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ 1) :
    (∫ x, ‖fieldScale w μ • w x‖ ^ 2 ∂μ) ≤ 1 ∧
    (∫ x, ‖v x - fieldScale w μ • w x‖ ^ 2 ∂μ) ≤
      ∫ x, ‖v x - w x‖ ^ 2 ∂μ := by
  have hvn : ‖hv.toLp v‖ ≤ 1 := by rw [← toL2_norm_sq hv] at hvm; nlinarith [norm_nonneg (hv.toLp v)]
  have hn := radial_norm_le_one (hw.toLp w)
  have hd := radial_sq_distance_le (hv.toLp v) (hw.toLp w) hvn
  rw [← fieldScale_eq hw] at hn hd
  constructor
  · change (∫ x, ‖(fieldScale w μ • w) x‖ ^ 2 ∂μ) ≤ 1
    rw [← toL2_norm_sq (hw.const_smul (fieldScale w μ)), MemLp.toLp_const_smul (fieldScale w μ) hw]
    nlinarith [norm_nonneg (fieldScale w μ • hw.toLp w)]
  · change (∫ x, ‖(v - fieldScale w μ • w) x‖ ^ 2 ∂μ) ≤ ∫ x, ‖(v - w) x‖ ^ 2 ∂μ
    rw [← toL2_norm_sq (hv.sub (hw.const_smul (fieldScale w μ))),
      ← toL2_norm_sq (hv.sub hw), MemLp.toLp_sub hv (hw.const_smul (fieldScale w μ)),
      MemLp.toLp_const_smul (fieldScale w μ) hw, MemLp.toLp_sub hv hw]
    exact hd

variable [CompleteSpace H]

theorem integrable_rankOne_field {f : X → H} (hf : MemLp f 2 μ) :
    Integrable (fun x => rankOneHermitian (f x)) μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  apply hi.mono' (continuous_rankOneHermitian.comp_aestronglyMeasurable hf.1)
  exact Eventually.of_forall (fun x => by simp only [rankOneHermitian_norm, le_refl])

/-- Integrated unhalved rank-one distance from L² mass and amplitude error.
The product in the estimate is integrated with its true local norms. -/
theorem rankOne_field_distance {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    {ε : ℝ} (hvm : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ 1)
    (hwm : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 1)
    (he : (∫ x, ‖v x - w x‖ ^ 2 ∂μ) ≤ ε) :
    Integrable (fun x => ‖rankOneHermitian (v x) - rankOneHermitian (w x)‖) μ ∧
      (∫ x, ‖rankOneHermitian (v x) - rankOneHermitian (w x)‖ ∂μ) ≤ 2 * Real.sqrt ε := by
  have hid := ((integrable_rankOne_field hv).sub (integrable_rankOne_field hw)).norm
  have hav : ‖hv.toLp v‖ ≤ 1 := by rw [← toL2_norm_sq hv] at hvm; nlinarith [norm_nonneg (hv.toLp v)]
  have haw : ‖hw.toLp w‖ ≤ 1 := by rw [← toL2_norm_sq hw] at hwm; nlinarith [norm_nonneg (hw.toLp w)]
  have hsum : (∫ x, ‖v x + w x‖ ^ 2 ∂μ) ≤ 4 := by
    change (∫ x, ‖(v + w) x‖ ^ 2 ∂μ) ≤ 4
    rw [← toL2_norm_sq (hv.add hw), MemLp.toLp_add hv hw]
    have hn := norm_add_le (hv.toLp v) (hw.toLp w)
    nlinarith [norm_nonneg (hv.toLp v + hw.toLp w)]
  have hm := (memLp_two_iff_integrable_sq_norm (hv.add hw).1).mp (hv.add hw)
  have hdiff := (memLp_two_iff_integrable_sq_norm (hv.sub hw).1).mp (hv.sub hw)
  obtain ⟨hgi, hgb⟩ := CVQKD.Continuous.integrated_sqrt_mul_le hm hdiff
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ => sq_nonneg _))
  refine ⟨hid, ?_⟩
  calc
    _ ≤ ∫ x, Real.sqrt (‖v x + w x‖ ^ 2 * ‖v x - w x‖ ^ 2) ∂μ := by
      apply integral_mono hid hgi
      intro x
      change ‖rankOneHermitian (v x) - rankOneHermitian (w x)‖ ≤
        Real.sqrt (‖v x + w x‖ ^ 2 * ‖v x - w x‖ ^ 2)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]
      exact rankOne_sub_norm_le_product _ _
    _ ≤ Real.sqrt (∫ x, ‖v x + w x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x - w x‖ ^ 2 ∂μ) := hgb
    _ ≤ 2 * Real.sqrt ε := by
      apply mul_le_mul _ (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (by norm_num)
      exact (Real.sqrt_le_sqrt hsum).trans_eq (by norm_num)

end CVQKD.Amplitude

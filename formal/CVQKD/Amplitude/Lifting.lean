import CVQKD.Amplitude.Synthesis
import CVQKD.TraceClass.PositiveSeries

/-! Aligned-field lifting with one global radial mass correction. This is
a reusable analytic lemma; the Gaussian application constructs its fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

omit [SeparableSpace H] in
theorem rankOne_radial_operator_le (v : H) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    operator (rankOneHermitian (r • v)) ≤ operator (rankOneHermitian v) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), rankOneHermitian_smul_complex]
  change operator (‖(r : ℂ)‖ ^ 2 • rankOneHermitian v) ≤ operator (rankOneHermitian v)
  rw [Complex.norm_real, Real.norm_of_nonneg hr0, operator_le_iff_positive_sub]
  have h : 0 ≤ 1 - r ^ 2 := by nlinarith
  simpa only [sub_smul, one_smul] using (rankOneHermitian_positive v).smul h

/-- The synthesized field is formed in the full Hilbert space, then rescaled
by one number. The real field is unchanged and may be subnormalised or zero. -/
theorem alignedField_lifting [SFinite μ] [SFinite ν]
    {a : X → ℂ} {v w : X × Y → H} {v₀ : Y → H} {c ε : ℝ}
    (hc : 0 ≤ c) (ha : MemLp a 2 μ)
    (hac : (∫ x, ‖a x‖ ^ 2 ∂μ) ≤ c)
    (hv : MemLp v 2 (μ.prod ν)) (hw : MemLp w 2 (μ.prod ν))
    (hv₀ : MemLp v₀ 2 ν) (heq : synthesis a v μ =ᵐ[ν] v₀)
    (hvm : (∫ y, ‖v₀ y‖ ^ 2 ∂ν) ≤ 1)
    (herr : (∫ z, ‖v z - w z‖ ^ 2 ∂μ.prod ν) ≤ ε) :
    ∃ w₀ : Y → H,
      MemLp w₀ 2 ν ∧ (∫ y, ‖w₀ y‖ ^ 2 ∂ν) ≤ 1 ∧
      (∫ y, ‖v₀ y - w₀ y‖ ^ 2 ∂ν) ≤ c * ε ∧
      Integrable (fun y => ‖rankOneHermitian (v₀ y) - rankOneHermitian (w₀ y)‖) ν ∧
      (∫ y, ‖rankOneHermitian (v₀ y) - rankOneHermitian (w₀ y)‖ ∂ν) ≤
        2 * Real.sqrt (c * ε) ∧
      (∀ᵐ y ∂ν, operator (rankOneHermitian (w₀ y)) ≤
        c • operator (densityIntegral (fun x => rankOneHermitian (w (x,y))) μ)) ∧
      (∀ y, (∀ x, w (x,y) = 0) → w₀ y = 0) := by
  let s := synthesis a w μ
  let w₀ := fun y => fieldScale s ν • s y
  have hs : MemLp s 2 ν := (synthesis_memLp_energy ha hw).1
  have hw₀ : MemLp w₀ 2 ν := hs.const_smul (fieldScale s ν)
  have hse : (∫ y, ‖v₀ y - s y‖ ^ 2 ∂ν) ≤ c * ε := by
    have hds := (synthesis_memLp_energy ha (hv.sub hw)).2
    have hid : (∫ y, ‖synthesis a (v-w) μ y‖ ^ 2 ∂ν) =
        ∫ y, ‖v₀ y - s y‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [synthesis_sub_ae ha hv hw, heq] with y hsub heq
      rw [hsub, Pi.sub_apply, heq]
    rw [hid] at hds
    exact hds.trans (mul_le_mul hac herr
      (integral_nonneg (fun _ => sq_nonneg _)) hc)
  obtain ⟨hm, hr⟩ := field_radial_properties hv₀ hs hvm
  have he : (∫ y, ‖v₀ y - w₀ y‖ ^ 2 ∂ν) ≤ c * ε := hr.trans hse
  obtain ⟨hei, hed⟩ := rankOne_field_distance hv₀ hw₀ hvm hm he
  refine ⟨w₀, hw₀, hm, he, hei, hed, ?_, ?_⟩
  · filter_upwards [memLp_fiber_right hw] with y hy
    calc
      _ ≤ operator (rankOneHermitian (s y)) :=
        rankOne_radial_operator_le _ (fieldScale_nonneg s) (fieldScale_le_one s)
      _ ≤ (∫ x, ‖a x‖ ^ 2 ∂μ) •
          operator (densityIntegral (fun x => rankOneHermitian (w (x,y))) μ) :=
        synthesis_operator_le ha hy
      _ ≤ _ := smul_le_smul_of_nonneg_right hac
        ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
          (densityIntegral_positive (integrable_rankOne_field hy)
            (Eventually.of_forall (fun _ => rankOneHermitian_positive _))))
  · intro y hy
    simp only [w₀, s, synthesis, hy, smul_zero, integral_zero]

end CVQKD.Amplitude

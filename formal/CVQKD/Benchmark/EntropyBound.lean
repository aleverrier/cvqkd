import CVQKD.Parallel.Probability.ThermalEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A loose checked scalar bound valid at the vacuum. No interval evaluator,
floating-point certificate, derivative gap or entropy concavity is used. -/
noncomputable section
open scoped ComplexOrder
namespace CVQKD.Benchmark
open CVQKD.Components CVQKD.Parallel.Probability

theorem neg_mul_log_le_twice_sqrt {x : ℝ} (hx : 0 ≤ x) :
    -x * Real.log x ≤ 2 * Real.sqrt x - 2 * x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    simp
  · have ht : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
    have hlog := Real.one_sub_inv_le_log_of_pos ht
    have h1 := mul_le_mul_of_nonneg_left hlog ht.le
    have he : Real.sqrt x * (1 - (Real.sqrt x)⁻¹) = Real.sqrt x - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ ht.ne']
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    rw [Real.log_sqrt hx] at h2
    have hs := Real.sq_sqrt hx
    nlinarith

theorem small_bosonicEntropyNats {x : ℝ} (hx : 0 ≤ x) (hxU : x ≤ 1 / 4096) :
    bosonicEntropyNats x ≤ 1 / 32 := by
  have hs : Real.sqrt x ≤ 1 / 64 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hp : 0 < x + 1 := by linarith
  have hlog : Real.log (x + 1) ≤ x := by
    simpa only [add_sub_cancel_right] using Real.log_le_sub_one_of_pos hp
  have h1 := mul_le_mul_of_nonneg_left hlog hp.le
  have h2 := neg_mul_log_le_twice_sqrt hx
  have hxx : x ^ 2 ≤ x := by nlinarith
  dsimp [bosonicEntropyNats]
  nlinarith

theorem log_two_lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

theorem log_two_lower_two_thirds : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  norm_num at h
  exact h

/-- A logarithmic bound at a fixed positive endpoint, including the vacuum.
It is sharper than the square-root envelope and needs no interval evaluator. -/
theorem neg_mul_log_le_quarter_log_two {x : ℝ} (hx : 0 ≤ x) (hxU : x ≤ 1 / 16) :
    -x * Real.log x ≤ Real.log 2 / 4 := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    have h := log_two_lower
    simp only [neg_zero, Real.log_zero, mul_zero]
    linarith
  · have hz : 0 < 16 * x := by positivity
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hz) hz.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hz.ne'] at h
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hpos.ne'] at h
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
    rw [h16] at h
    have hm := mul_le_mul_of_nonneg_right hxU
      (show 0 ≤ 4 * Real.log 2 - 1 by linarith [log_two_lower])
    nlinarith

theorem bosonicEntropyNats_sixteenth {x : ℝ} (hx : 0 ≤ x) (hxU : x ≤ 1 / 16) :
    bosonicEntropyNats x ≤ 17 / 256 + Real.log 2 / 4 := by
  have hp : 0 < x + 1 := by linarith
  have hl : Real.log (x + 1) ≤ x := by
    simpa only [add_sub_cancel_right] using Real.log_le_sub_one_of_pos hp
  have hm := mul_le_mul_of_nonneg_left hl hp.le
  have hn := neg_mul_log_le_quarter_log_two hx hxU
  have hs : x ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
    (sq_le_sq₀ hx (by norm_num)).mpr hxU
  dsimp [bosonicEntropyNats]
  nlinarith

/-- The actual sorted covariance expression is controlled through the existing
unsorted thermal identity. The conditional subtraction is discarded only after
its nonnegativity is proved from physicality. -/
theorem componentHolevo_le_eighth
    (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (h₁ : symplecticFirst Λ ≤ 1 + 1 / 2048)
    (h₂ : symplecticSecond Λ ≤ 1 + 1 / 2048) :
    componentCovarianceHolevoBits Λ ≤ 1 / 8 := by
  have hl₁ := symplecticFirst_one_le Λ hΛ
  have hl₂ := symplecticSecond_one_le Λ hΛ
  have hlc := symplecticConditional_one_le Λ hΛ
  have he₁ := small_bosonicEntropyNats
    (show 0 ≤ (symplecticFirst Λ - 1) / 2 by linarith)
    (show (symplecticFirst Λ - 1) / 2 ≤ 1 / 4096 by linarith)
  have he₂ := small_bosonicEntropyNats
    (show 0 ≤ (symplecticSecond Λ - 1) / 2 by linarith)
    (show (symplecticSecond Λ - 1) / 2 ≤ 1 / 4096 by linarith)
  rw [← thermalEntropy_thermalRatio hl₁] at he₁
  rw [← thermalEntropy_thermalRatio hl₂] at he₂
  have hc := thermalRatio_mem_unit hlc
  have hec := thermalEntropy_nonneg hc.1 hc.2
  rw [← component_thermalEntropy_difference Λ hΛ]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  nlinarith [log_two_lower]

/-- The confidence region for the realistic block allows occupation up to
1/16. The exact thermal identity and logarithmic envelope give 3/4 bit. -/
theorem componentHolevo_le_three_quarters
    (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (h₁ : symplecticFirst Λ ≤ 9 / 8)
    (h₂ : symplecticSecond Λ ≤ 9 / 8) :
    componentCovarianceHolevoBits Λ ≤ 3 / 4 := by
  have hl₁ := symplecticFirst_one_le Λ hΛ
  have hl₂ := symplecticSecond_one_le Λ hΛ
  have hlc := symplecticConditional_one_le Λ hΛ
  have he₁ := bosonicEntropyNats_sixteenth
    (show 0 ≤ (symplecticFirst Λ - 1) / 2 by linarith)
    (show (symplecticFirst Λ - 1) / 2 ≤ 1 / 16 by linarith)
  have he₂ := bosonicEntropyNats_sixteenth
    (show 0 ≤ (symplecticSecond Λ - 1) / 2 by linarith)
    (show (symplecticSecond Λ - 1) / 2 ≤ 1 / 16 by linarith)
  rw [← thermalEntropy_thermalRatio hl₁] at he₁
  rw [← thermalEntropy_thermalRatio hl₂] at he₂
  have hc := thermalRatio_mem_unit hlc
  have hec := thermalEntropy_nonneg hc.1 hc.2
  rw [← component_thermalEntropy_difference Λ hΛ]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  nlinarith [log_two_lower_two_thirds]

end CVQKD.Benchmark

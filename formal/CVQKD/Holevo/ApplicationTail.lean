import CVQKD.Benchmark.ScalarTails

/-! A fixed Chernoff parameter 1/10 for the unchanged exact Gamma CDF.
This specialization avoids enumerating a distribution-sized finite sum. -/
noncomputable section
open MeasureTheory Set
namespace CVQKD.HolevoApplication

private theorem integral_rate_eleven_tenths (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-((11 / 10) * x)) * x ^ k) =
      (10 / 11 : ℝ) ^ (k + 1) * (k.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (k : ℝ) + 1) (by norm_num : (0 : ℝ) < 11 / 10)
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  have he : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast] at h
  simpa only [mul_comm, one_div_div] using h

private theorem integrableOn_rate_eleven_tenths (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-((11 / 10) * x)) * x ^ k) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rate_eleven_tenths]
  positivity

/-- Exact existing CDF bounded by the fixed positive-tilt Gamma integral. -/
theorem photonBallTail_le_exp_tenth {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) :
    CVQKD.Energy.photonBallTail m L R ≤
      Real.exp (R / 10 - ((m + L : ℕ) : ℝ) * Real.log (11 / 10)) := by
  let k := m + L - 1
  have hk : k + 1 = m + L := by dsimp [k]; omega
  have hsub : Ioc (0 : ℝ) R ⊆ Ioi 0 := fun _ hx => hx.1
  have h1 := (CVQKD.Energy.integrableOn_exp_neg_mul_pow_Ioi k).mono_set hsub
  have h2 := (integrableOn_rate_eleven_tenths k).mono_set hsub
  have hcmp : (∫ x in Ioc (0 : ℝ) R, Real.exp (-x) * x ^ k) ≤
      Real.exp (R / 10) * ∫ x in Ioi (0 : ℝ), Real.exp (-((11 / 10) * x)) * x ^ k := by
    calc
      _ ≤ ∫ x in Ioc (0 : ℝ) R, Real.exp (R / 10) *
          (Real.exp (-((11 / 10) * x)) * x ^ k) := by
        apply setIntegral_mono_on h1 (h2.const_mul _) measurableSet_Ioc
        intro x hx
        have he : Real.exp (-x) ≤ Real.exp (R / 10) * Real.exp (-((11 / 10) * x)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hx.2])
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he (pow_nonneg hx.1.le k)
      _ = Real.exp (R / 10) * ∫ x in Ioc (0 : ℝ) R,
          Real.exp (-((11 / 10) * x)) * x ^ k := integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply setIntegral_mono_set (integrableOn_rate_eleven_tenths k)
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.le k)
        · exact Filter.Eventually.of_forall hsub
  rw [CVQKD.Energy.photonBallTail_eq_integral hm, integral_Icc_eq_integral_Ioc]
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr hfac.le)
  rw [integral_rate_eleven_tenths] at h
  have hp : (10 / 11 : ℝ) ^ (m + L) =
      Real.exp (-((m + L : ℕ) : ℝ) * Real.log (11 / 10)) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 11 / 10)]
    norm_num [← inv_pow]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (Real.exp (R / 10) *
        ((10 / 11 : ℝ) ^ (k + 1) * k.factorial)) := h
    _ = Real.exp (R / 10) * (10 / 11 : ℝ) ^ (m + L) := by rw [hk]; field_simp
    _ = _ := by rw [hp, ← Real.exp_add]; congr 1; ring

end CVQKD.HolevoApplication

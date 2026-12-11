import CVQKD.Energy.GammaTail
import CVQKD.Gaussian.BetaBinomial
import CVQKD.Benchmark.EntropyBound

/-! Elementary exponential tail bounds for the existing exact Gamma integral
and beta survival. Natural exponents and sums are handled symbolically, with
no enumeration of a benchmark-sized binomial or Gamma sum. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace CVQKD.Benchmark

theorem half_pow_eq_exp (k : ℕ) :
    (1 / 2 : ℝ) ^ k = Real.exp (-(k : ℝ) * Real.log 2) := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp [one_div]

theorem exp_neg_nat_le_half_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  rw [half_pow_eq_exp]
  apply Real.exp_le_exp.mpr
  have hl : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem integral_rate_two (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-(2 * x)) * x ^ k) =
      (1 / 2 : ℝ) ^ (k + 1) * (k.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (k : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  have he : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast] at h
  simpa only [mul_comm] using h

theorem integrableOn_rate_two (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-(2 * x)) * x ^ k) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rate_two]
  positivity

/-- Positive Chernoff parameter one, connected to the exact existing CDF.
The rate-two integral is evaluated symbolically via the proved Gamma identity. -/
theorem photonBallTail_le_exp_half_pow {m : ℕ} (hm : 1 ≤ m) (L : ℕ)
    (R : ℝ) :
    CVQKD.Energy.photonBallTail m L R ≤ Real.exp R * (1 / 2 : ℝ) ^ (m + L) := by
  let k := m + L - 1
  have hk : k + 1 = m + L := by dsimp [k]; omega
  have hsub : Ioc (0 : ℝ) R ⊆ Ioi 0 := fun _ hx => hx.1
  have h1 := (CVQKD.Energy.integrableOn_exp_neg_mul_pow_Ioi k).mono_set hsub
  have h2 := (integrableOn_rate_two k).mono_set hsub
  have hcmp : (∫ x in Ioc (0 : ℝ) R, Real.exp (-x) * x ^ k) ≤
      Real.exp R * ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * x)) * x ^ k := by
    calc
      _ ≤ ∫ x in Ioc (0 : ℝ) R, Real.exp R * (Real.exp (-(2 * x)) * x ^ k) := by
        apply setIntegral_mono_on h1 (h2.const_mul _) measurableSet_Ioc
        intro x hx
        have he : Real.exp (-x) ≤ Real.exp R * Real.exp (-(2 * x)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hx.2])
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he (pow_nonneg hx.1.le k)
      _ = Real.exp R * ∫ x in Ioc (0 : ℝ) R, Real.exp (-(2 * x)) * x ^ k :=
        integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply setIntegral_mono_set (integrableOn_rate_two k)
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.le k)
        · exact Filter.Eventually.of_forall hsub
  rw [CVQKD.Energy.photonBallTail_eq_integral hm,
    integral_Icc_eq_integral_Ioc]
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr hfac.le)
  rw [integral_rate_two] at h
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (Real.exp R * ((1 / 2 : ℝ) ^ (k + 1) * k.factorial)) := h
    _ = _ := by rw [hk]; field_simp

/-- A symbolic weighted binomial bound with inclusive lower-tail boundary. -/
theorem binomial_lower_tail_le (N K : ℕ) (hKN : K ≤ N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ j ∈ Finset.range (K + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)) ≤
      (1 / 2 : ℝ) ^ (N - K) * (2 - p) ^ N := by
  let w (j : ℕ) := (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hs : (2 : ℝ) ^ (N - K) * (∑ j ∈ Finset.range (K + 1), w j) ≤ (2 - p) ^ N := by
    calc
      _ = ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ (N - K) * w j := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ (N - j) * w j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjK : j ≤ K := by simpa using (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (hw j)
      _ ≤ ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ (N - j) * w j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro j _ _
        positivity
      _ = (p + 2 * (1 - p)) ^ N := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [w]
        rw [mul_pow]
        ring
      _ = (2 - p) ^ N := by congr 1; ring
  have hd : 0 < (2 : ℝ) ^ (N - K) := by positivity
  have h : (∑ j ∈ Finset.range (K + 1), w j) ≤ (2 - p) ^ N / (2 : ℝ) ^ (N - K) :=
    (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hs)
  simpa [w, one_div, inv_pow, div_eq_mul_inv, mul_comm] using h

/-- The preceding polynomial is the exact existing beta survival. -/
theorem beta_survival_le (n K : ℕ) (hn : 4 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - CVQKD.Gaussian.regularizedBeta n K p ≤
      Real.exp (-((n - 3 : ℕ) : ℝ) * Real.log 2 + ((n + K - 3 : ℕ) : ℝ) * (1 - p)) := by
  rw [← CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta hn,
    CVQKD.Gaussian.betaSurvival_eq_binomial_sum hn]
  have hnK : K ≤ n + K - 3 := by omega
  have hp : 0 ≤ 2 - p := by linarith
  have hpE : 2 - p ≤ Real.exp (1 - p) := by
    linarith [Real.add_one_le_exp (1 - p)]
  calc
    _ ≤ (1 / 2 : ℝ) ^ (n + K - 3 - K) * (2 - p) ^ (n + K - 3) :=
      binomial_lower_tail_le _ _ hnK hp0 hp1
    _ ≤ (1 / 2 : ℝ) ^ (n + K - 3 - K) * (Real.exp (1 - p)) ^ (n + K - 3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpE _) (by positivity)
    _ = _ := by
      rw [show n + K - 3 - K = n - 3 by omega, half_pow_eq_exp,
        ← Real.exp_nat_mul, ← Real.exp_add]

end CVQKD.Benchmark

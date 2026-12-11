import CVQKD.Parallel.Probability.Common
import CVQKD.Parallel.Probability.ConfidenceCore

/-! Exact rate-one Gamma MGF consequences, and the algebra converting them to
the manuscript confidence bands. Actual component MGFs are supplied separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
namespace CVQKD.Parallel.Probability

theorem integrable_exp_centered {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ) (n : ℕ) (θ : ℝ)
    (hi : Integrable (fun x => Real.exp (θ * G x)) μ) :
    Integrable (fun x => Real.exp (θ * (G x - (n : ℝ)))) μ := by
  simpa only [sub_eq_add_neg, mul_add, Real.exp_add] using
    hi.mul_const (Real.exp (θ * -(n : ℝ)))

theorem mgf_centered_gamma {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ) (n : ℕ) {θ : ℝ} (hθ : θ < 1)
    (hm : mgf G μ θ = ((1 - θ)⁻¹) ^ n) :
    mgf (fun x => G x - (n : ℝ)) μ θ =
      Real.exp ((n : ℝ) * (-θ - Real.log (1 - θ))) := by
  simp_rw [sub_eq_add_neg (G _)]
  rw [mgf_add_const, hm]
  have he : ((1 - θ)⁻¹) ^ n = Real.exp (-(n : ℝ) * Real.log (1 - θ)) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hθ), inv_pow]
  rw [he, ← Real.exp_add]
  congr 1
  ring

/-- Exact requested upper threshold from the rate-one Gamma MGF. -/
theorem gamma_mgf_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω → ℝ) (n : ℕ) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u)
    (hi : ∀ θ, θ < 1 → Integrable (fun x => Real.exp (θ * G x)) μ)
    (hm : ∀ θ, θ < 1 → mgf G μ θ = ((1 - θ)⁻¹) ^ n) :
    μ.real {x | Real.sqrt (2 * (n : ℝ) * u) + u < G x - (n : ℝ)} ≤ Real.exp (-u) := by
  apply subgamma_upper_tail μ (fun x => G x - (n : ℝ)) (Nat.cast_pos.mpr hn) hu
  · intro θ _ hθ
    exact integrable_exp_centered μ G n θ (hi θ hθ)
  · intro θ hθ0 hθ1
    rw [mgf_centered_gamma μ G n hθ1 (hm θ hθ1), Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (gamma_cumulant_upper hθ0 hθ1) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [mul_div_assoc] using h

/-- Exact requested lower threshold from the rate-one Gamma MGF. -/
theorem gamma_mgf_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω → ℝ) (n : ℕ) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u)
    (hi : ∀ θ, θ < 1 → Integrable (fun x => Real.exp (θ * G x)) μ)
    (hm : ∀ θ, θ < 1 → mgf G μ θ = ((1 - θ)⁻¹) ^ n) :
    μ.real {x | G x - (n : ℝ) < -Real.sqrt (2 * (n : ℝ) * u)} ≤ Real.exp (-u) := by
  apply subgaussian_lower_tail μ (fun x => G x - (n : ℝ)) (Nat.cast_pos.mpr hn) hu
  · intro θ hθ
    exact integrable_exp_centered μ G n θ (hi θ (by linarith))
  · intro θ hθ
    have hθ1 : θ < 1 := by linarith
    rw [mgf_centered_gamma μ G n hθ1 (hm θ hθ1), Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (gamma_cumulant_lower hθ) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [mul_div_assoc] using h

/-- The square-root factor is unchanged when passing between norms and averages. -/
theorem confidence_sqrt_scale {n u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) :
    n * Real.sqrt (2 * u / n) = Real.sqrt (2 * n * u) := by
  have hq : 0 ≤ 2 * u / n := by positivity
  have hs := Real.sq_sqrt hq
  have hsn := Real.sq_sqrt (show 0 ≤ 2 * n * u by positivity)
  have hnq : n ^ 2 * (2 * u / n) = 2 * n * u := by field_simp
  have he : (n * Real.sqrt (2 * u / n)) ^ 2 = (Real.sqrt (2 * n * u)) ^ 2 := by
    rw [mul_pow, hs, hsn, hnq]
  exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp he

/-- Literal equivalence between the upper confidence-band violation and its tail. -/
theorem upper_confidence_band_iff (n : ℕ) (hn : 0 < n) {u v x : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) :
    kappaPlus n u * v < x / (n : ℝ) ↔
      Real.sqrt (2 * (n : ℝ) * u) + u < x / v - (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs := confidence_sqrt_scale hnR hu
  rw [lt_div_iff₀ hnR, lt_sub_iff_add_lt, lt_div_iff₀ hv]
  suffices h : kappaPlus n u * v * (n : ℝ) =
      (Real.sqrt (2 * (n : ℝ) * u) + u + (n : ℝ)) * v by rw [h]
  unfold kappaPlus
  rw [← hs]
  field_simp
  ring

/-- Literal equivalence between the lower confidence-band violation and its tail. -/
theorem lower_confidence_band_iff (n : ℕ) (hn : 0 < n) {u v x : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) :
    x / (n : ℝ) < kappaMinus n u * v ↔
      x / v - (n : ℝ) < -Real.sqrt (2 * (n : ℝ) * u) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs := confidence_sqrt_scale hnR hu
  rw [div_lt_iff₀ hnR, sub_lt_iff_lt_add, div_lt_iff₀ hv]
  suffices h : kappaMinus n u * v * (n : ℝ) =
      (-Real.sqrt (2 * (n : ℝ) * u) + (n : ℝ)) * v by rw [h]
  unfold kappaMinus
  rw [← hs]
  ring

end CVQKD.Parallel.Probability

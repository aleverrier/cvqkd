import CVQKD.Parallel.Probability.GammaTails
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A convex mixture of normalized Gamma-moment statistics obeys the same
conservative concentration bounds. No independence between the statistics is
assumed. The actual optical-law instantiation is provided separately. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability

theorem exp_weighted_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y θ : ℝ) :
    Real.exp (θ * (a * x + b * y)) ≤
      a * Real.exp (θ * x) + b * Real.exp (θ * y) := by
  have h := convexOn_exp.2 (Set.mem_univ (θ*x)) (Set.mem_univ (θ*y)) ha hb hab
  simpa only [smul_eq_mul, show a * (θ*x) + b * (θ*y) = θ * (a*x+b*y) by ring] using h

/-- Exact individual MGFs imply an upper MGF bound for a convex combination,
even when its two summands are statistically dependent. -/
theorem convex_mgf_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (n : ℕ)
    (hf : Measurable f) (hg : Measurable g)
    {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hif : Integrable (fun x => Real.exp (θ * f x)) μ)
    (hig : Integrable (fun x => Real.exp (θ * g x)) μ)
    (hmf : mgf f μ θ = ((1-θ)⁻¹)^n)
    (hmg : mgf g μ θ = ((1-θ)⁻¹)^n) :
    Integrable (fun x => Real.exp (θ * (a*f x+b*g x))) μ ∧
    mgf (fun x => a*f x+b*g x) μ θ ≤ ((1-θ)⁻¹)^n := by
  have hi := (hif.const_mul a).add (hig.const_mul b)
  have hpoint := fun x => exp_weighted_le ha hb hab (f x) (g x) θ
  have hmeas : Measurable (fun x => Real.exp (θ * (a*f x+b*g x))) :=
    (((hf.const_mul a).add (hg.const_mul b)).const_mul θ).exp
  have hi' := hi.mono' hmeas.aestronglyMeasurable (ae_of_all μ (fun x => by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply] using hpoint x))
  refine ⟨hi', ?_⟩
  calc
    _ ≤ ∫ x, a * Real.exp (θ * f x) + b * Real.exp (θ * g x) ∂μ :=
      integral_mono hi' hi hpoint
    _ = a * mgf f μ θ + b * mgf g μ θ := by
      rw [integral_add (hif.const_mul a) (hig.const_mul b), integral_const_mul,
        integral_const_mul]
      rfl
    _ = ((1-θ)⁻¹)^n := by rw [hmf, hmg, ← add_mul, hab, one_mul]

theorem mgf_centered_gamma_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ) (n : ℕ) {θ : ℝ} (hθ : θ < 1)
    (hm : mgf G μ θ ≤ ((1-θ)⁻¹)^n) :
    mgf (fun x => G x - (n : ℝ)) μ θ ≤
      Real.exp ((n : ℝ) * (-θ - Real.log (1-θ))) := by
  simp_rw [sub_eq_add_neg (G _)]
  rw [mgf_add_const]
  have he : ((1-θ)⁻¹)^n = Real.exp (-(n : ℝ) * Real.log (1-θ)) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hθ), inv_pow]
  calc
    _ ≤ ((1-θ)⁻¹)^n * Real.exp (θ * -(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = _ := by rw [he, ← Real.exp_add]; congr 1; ring

theorem bounded_gamma_mgf_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω → ℝ) (n : ℕ) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u)
    (hi : ∀ θ, θ < 1 → Integrable (fun x => Real.exp (θ * G x)) μ)
    (hm : ∀ θ, θ < 1 → mgf G μ θ ≤ ((1-θ)⁻¹)^n) :
    μ.real {x | Real.sqrt (2 * (n : ℝ) * u) + u < G x - (n : ℝ)} ≤ Real.exp (-u) := by
  apply subgamma_upper_tail μ (fun x => G x - (n : ℝ)) (Nat.cast_pos.mpr hn) hu
  · intro θ _ hθ
    exact integrable_exp_centered μ G n θ (hi θ hθ)
  · intro θ hθ0 hθ1
    apply (mgf_centered_gamma_le μ G n hθ1 (hm θ hθ1)).trans
    rw [Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (gamma_cumulant_upper hθ0 hθ1)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [mul_div_assoc] using h

theorem bounded_gamma_mgf_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω → ℝ) (n : ℕ) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u)
    (hi : ∀ θ, θ < 1 → Integrable (fun x => Real.exp (θ * G x)) μ)
    (hm : ∀ θ, θ < 1 → mgf G μ θ ≤ ((1-θ)⁻¹)^n) :
    μ.real {x | G x - (n : ℝ) < -Real.sqrt (2 * (n : ℝ) * u)} ≤ Real.exp (-u) := by
  apply subgaussian_lower_tail μ (fun x => G x - (n : ℝ)) (Nat.cast_pos.mpr hn) hu
  · intro θ hθ
    exact integrable_exp_centered μ G n θ (hi θ (by linarith))
  · intro θ hθ
    have hθ1 : θ < 1 := by linarith
    apply (mgf_centered_gamma_le μ G n hθ1 (hm θ hθ1)).trans
    rw [Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (gamma_cumulant_lower hθ)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [mul_div_assoc] using h

end CVQKD.HolevoScore

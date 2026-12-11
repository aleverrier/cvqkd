import CVQKD.Parallel.Probability.GaussianCopies
import CVQKD.Parallel.Probability.Confidence

/-! The exact six actual norm MGFs and the empirical Gram coordinate identities.
In particular the imaginary signs follow from `c = E[conj X * Y]`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- The six literal vectors in manuscript order. -/
def sixRecord (n : ℕ) (j : Fin 6) (z : Records n) : Outcome n :=
  ![z.1, z.2, z.1 + z.2, z.1 - z.2,
    z.1 + Complex.I • z.2, z.1 - Complex.I • z.2] j

private theorem norm_add_smul_sq (n : ℕ) (z : Records n) (b : ℂ) :
    ‖z.1 + b • z.2‖ ^ 2 = ‖z.1‖ ^ 2 + ‖b‖ ^ 2 * ‖z.2‖ ^ 2 +
      2 * (b * ∑ i : Fin n, conj (z.1 i) * z.2 i).re := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, inner_smul_right, PiLp.inner_apply]
  simp only [RCLike.inner_apply', RCLike.re_eq_complex_re]
  ring

/-- All six Gram linear forms are exactly the normalized actual squared norms. -/
theorem sixForm_empiricalGram (n : ℕ) (j : Fin 6) (z : Records n) :
    sixForm j (empiricalGram n z) = ‖sixRecord n j z‖ ^ 2 / (n : ℝ) := by
  have h1 := norm_add_smul_sq n z (1 : ℂ)
  have hm := norm_add_smul_sq n z (-1 : ℂ)
  have hi := norm_add_smul_sq n z Complex.I
  have hmi := norm_add_smul_sq n z (-Complex.I)
  simp only [one_smul, neg_smul, one_mul, norm_one, norm_neg,
    one_pow, one_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, neg_mul, neg_neg] at h1 hm hi hmi
  fin_cases j <;> dsimp [sixForm, empiricalGram, sixRecord]
  · rw [h1]; ring
  · simp only [sub_eq_add_neg]
    rw [hm]; ring
  · rw [hi, Complex.norm_I]; ring
  · simp only [sub_eq_add_neg]
    rw [hmi, Complex.norm_I]; ring

private theorem sixForm_component_linear (Λ : ParameterMatrix) :
    sixForm 0 (componentParameters Λ) = gaussianLinearVariance Λ 0 ∧
    sixForm 2 (componentParameters Λ) = gaussianLinearVariance Λ 1 ∧
    sixForm 3 (componentParameters Λ) = gaussianLinearVariance Λ (-1) ∧
    sixForm 4 (componentParameters Λ) = gaussianLinearVariance Λ Complex.I ∧
    sixForm 5 (componentParameters Λ) = gaussianLinearVariance Λ (-Complex.I) := by
  simp [sixForm, componentParameters, gaussianLinearVariance, Complex.mul_re, sub_eq_add_neg]

/-- Each of the six variance parameters is positive for an admissible component. -/
theorem sixForm_component_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) :
    0 < sixForm j (componentParameters Λ) := by
  obtain ⟨h0, h2, h3, h4, h5⟩ := sixForm_component_linear Λ
  fin_cases j <;> dsimp [sixForm, componentParameters, sixRecord] at *
  · rw [h0]; exact gaussianLinearVariance_pos Λ hΛ 0
  · exact lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  · rw [h2]; exact gaussianLinearVariance_pos Λ hΛ 1
  · rw [h3]; exact gaussianLinearVariance_pos Λ hΛ (-1)
  · rw [h4]; exact gaussianLinearVariance_pos Λ hΛ Complex.I
  · rw [h5]; exact gaussianLinearVariance_pos Λ hΛ (-Complex.I)

/-- Exact six-statistic MGF integral for the actual classical density. -/
theorem integral_classicalSixMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    (∫ z : Records n, Real.exp (t * ‖sixRecord n j z‖ ^ 2) *
      classicalDensity n Λ z ∂recordMeasure n) =
      ((1 - t * sixForm j (componentParameters Λ))⁻¹) ^ n := by
  obtain ⟨h0, h2, h3, h4, h5⟩ := sixForm_component_linear Λ
  fin_cases j <;> dsimp [sixForm, componentParameters, sixRecord] at *
  · rw [h0] at ht ⊢
    simpa [classicalLinearMGF] using integral_classicalLinearMGF n Λ hΛ 0 ht
  · exact integral_classicalBobMGF n Λ hΛ ht
  · rw [h2] at ht ⊢
    simpa [classicalLinearMGF] using integral_classicalLinearMGF n Λ hΛ 1 ht
  · rw [h3] at ht ⊢
    simpa [classicalLinearMGF, sub_eq_add_neg] using
      integral_classicalLinearMGF n Λ hΛ (-1) ht
  · rw [h4] at ht ⊢
    simpa [classicalLinearMGF] using
      integral_classicalLinearMGF n Λ hΛ Complex.I ht
  · rw [h5] at ht ⊢
    simpa [classicalLinearMGF, sub_eq_add_neg] using
      integral_classicalLinearMGF n Λ hΛ (-Complex.I) ht

private theorem integrable_classicalLinearMGF_explicit (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) {t : ℝ}
    (ht : t * gaussianLinearVariance Λ b < 1) :
    Integrable (fun z : Records n => Real.exp (t * ‖z.1 + b • z.2‖ ^ 2) *
      classicalDensity n Λ z) (recordMeasure n) := by
  have h := integrable_classicalLinearMGF n Λ hΛ b ht
  unfold classicalLinearMGF at h
  exact h

theorem integrable_classicalSixMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    Integrable (fun z : Records n => Real.exp (t * ‖sixRecord n j z‖ ^ 2) *
      classicalDensity n Λ z) (recordMeasure n) := by
  obtain ⟨h0, h2, h3, h4, h5⟩ := sixForm_component_linear Λ
  fin_cases j <;> dsimp [sixForm, componentParameters, sixRecord] at *
  · rw [h0] at ht
    simpa using integrable_classicalLinearMGF_explicit n Λ hΛ 0 ht
  · exact integrable_classicalBobMGF n Λ hΛ ht
  · rw [h2] at ht
    simpa using integrable_classicalLinearMGF_explicit n Λ hΛ 1 ht
  · rw [h3] at ht
    simpa [sub_eq_add_neg] using
      integrable_classicalLinearMGF_explicit n Λ hΛ (-1) ht
  · rw [h4] at ht
    simpa using
      integrable_classicalLinearMGF_explicit n Λ hΛ Complex.I ht
  · rw [h5] at ht
    simpa [sub_eq_add_neg] using
      integrable_classicalLinearMGF_explicit n Λ hΛ (-Complex.I) ht

/-- Exact MGFs from the trace of original comparison components for every one
of the six vectors and all copies. This is not a coherent-attack confidence law. -/
theorem integral_actualSixMGF (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    (∫ z : Records n, Real.exp (t * ‖sixRecord n j z‖ ^ 2) *
      realTrace (componentDensity n Set.univ Λ z) ∂recordMeasure n) =
      ((1 - t * sixForm j (componentParameters Λ))⁻¹) ^ n := by
  simp_rw [componentDensity_trace_eq_classicalDensity n hn Λ hΛ]
  exact integral_classicalSixMGF n Λ hΛ j ht

end CVQKD.Parallel.Probability

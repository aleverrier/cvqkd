import CVQKD.Components.OneCopyUnconditionalSpectrum

/-! Exact boundary checks for the actual unconditional spectral parameters.
Pure factors and singular matrices are included; no phase or ratio is inverted. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem unconditionalSqueezing_zero_of_correlation_zero (Λ : ParameterMatrix)
    (hc : recordedCorrelation Λ = 0) : unconditionalSqueezing Λ = 0 := by
  simp only [unconditionalSqueezing, hc, map_zero, mul_zero, zero_div]

theorem unconditionalFirstRatio_of_correlation_zero (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hc : recordedCorrelation Λ = 0) :
    unconditionalFirstRatio Λ = 1 - alicePrecision Λ := by
  have h := unconditional_squeezedCoeffA Λ hΛ
  rw [unconditionalSqueezing_zero_of_correlation_zero Λ hc] at h
  simpa only [squeezedThermalCoeffA, squeezedThermalGap, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero, mul_one, div_one] using h

theorem unconditionalSecondRatio_of_correlation_zero (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hc : recordedCorrelation Λ = 0) :
    unconditionalSecondRatio Λ = 1 - bobPrecision Λ := by
  have h := unconditional_squeezedCoeffB Λ hΛ
  rw [unconditionalSqueezing_zero_of_correlation_zero Λ hc] at h
  simpa only [squeezedThermalCoeffB, squeezedThermalGap, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero, mul_one, div_one] using h

/-- Off-diagonal parameters give the ordered product-thermal ratios, even if
one entry vanishes. The Eve basis itself is still supplied by the actual columns. -/
theorem unconditionalRatios_offDiagonal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (h₀₀ : Λ 0 0 = 0) (h₁₁ : Λ 1 1 = 0) :
    unconditionalSqueezing Λ = 0 ∧ unconditionalFirstRatio Λ = ‖Λ 0 1‖ ^ 2 ∧
      unconditionalSecondRatio Λ = ‖Λ 1 0‖ ^ 2 := by
  have hc : recordedCorrelation Λ = 0 := by
    rw [recordedCorrelation_eq_precision Λ hΛ]
    simp only [precisionCorrelation, h₀₀, h₁₁, map_zero, mul_zero, zero_mul, zero_div, add_zero]
  refine ⟨unconditionalSqueezing_zero_of_correlation_zero Λ hc, ?_, ?_⟩
  · rw [unconditionalFirstRatio_of_correlation_zero Λ hΛ hc]
    simp [alicePrecision, evePairGap, h₁₁]
  · rw [unconditionalSecondRatio_of_correlation_zero Λ hΛ hc]
    simp [bobPrecision, evePairGap, h₁₁]

/-- Diagonal parameters have two pure thermal factors. Their actual Eve vector
can be squeezed and need not be the vacuum. -/
theorem unconditionalRatios_diagonal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (h₀₁ : Λ 0 1 = 0) (h₁₀ : Λ 1 0 = 0) :
    unconditionalFirstRatio Λ = 0 ∧ unconditionalSecondRatio Λ = 0 := by
  have hscale := unconditionalSqueezing_gap_pos Λ hΛ
  have hg := (unconditional_thermalGap_pos Λ hΛ).ne'
  constructor
  · have h := unconditional_squeezedCoeffA Λ hΛ
    have ha : alicePrecision Λ = 1 := by simp [alicePrecision, h₀₁]
    rw [ha, sub_self, squeezedThermalCoeffA] at h
    have hz := (div_eq_iff hg).mp h
    simp only [zero_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right hscale.ne'
  · have h := unconditional_squeezedCoeffB Λ hΛ
    have hb : bobPrecision Λ = 1 := by simp [bobPrecision, h₁₀]
    rw [hb, sub_self, squeezedThermalCoeffB] at h
    have hz := (div_eq_iff hg).mp h
    simp only [zero_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right hscale.ne'

theorem unconditionalRatios_zero : unconditionalFirstRatio 0 = 0 ∧ unconditionalSecondRatio 0 = 0 := by
  apply unconditionalRatios_diagonal
  · simpa only [Matrix.conjTranspose_zero, zero_mul, sub_zero] using
      (Matrix.PosDef.one : (1 : ParameterMatrix).PosDef)
  · rfl
  · rfl

theorem positiveUnconditionalIndex_zero_first (Λ : ParameterMatrix)
    (hr : unconditionalFirstRatio Λ = 0) (k : ℕ × ℕ) :
    0 < unconditionalWeight Λ k ↔ k.1 = 0 ∧ 0 < thermalWeight (unconditionalSecondRatio Λ) k.2 := by
  rw [unconditionalWeight, twoModeThermalWeight_eq, hr, thermalWeight]
  rcases k with ⟨k,l⟩
  cases k <;> simp

theorem positiveUnconditionalIndex_zero_second (Λ : ParameterMatrix)
    (hr : unconditionalSecondRatio Λ = 0) (k : ℕ × ℕ) :
    0 < unconditionalWeight Λ k ↔ 0 < thermalWeight (unconditionalFirstRatio Λ) k.1 ∧ k.2 = 0 := by
  rw [unconditionalWeight, twoModeThermalWeight_eq, hr]
  rcases k with ⟨k,l⟩
  cases l <;> simp [thermalWeight]

theorem positiveUnconditionalIndex_zero_ratios (Λ : ParameterMatrix)
    (hr₁ : unconditionalFirstRatio Λ = 0) (hr₂ : unconditionalSecondRatio Λ = 0) (k : ℕ × ℕ) :
    0 < unconditionalWeight Λ k ↔ k = (0,0) := by
  rw [positiveUnconditionalIndex_zero_first Λ hr₁, hr₂]
  rcases k with ⟨k,l⟩
  cases l <;> simp [thermalWeight]

end CVQKD.Components

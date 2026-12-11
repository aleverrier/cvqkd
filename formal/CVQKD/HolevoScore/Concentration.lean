import CVQKD.HolevoScore.ConvexMGF
import CVQKD.HolevoScore.QuadraticForm
import CVQKD.Parallel.Probability.ParameterEstimation

/-! Positive quadratic-score concentration under the literal optical component
law. A triangular positive decomposition and convexity of exp give the required
conservative MGF bound directly; the summands need not be independent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory ProbabilityTheory
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability CVQKD.Components CVQKD.VirtualSymmetry
  CVQKD.Heterodyne CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def standardizedLinear (n : ℕ) (Λ : ParameterMatrix) (b : ℂ) (z : Records n) : ℝ :=
  ‖z.1+b • z.2‖^2 / gaussianLinearVariance Λ b

theorem measurable_standardizedLinear (n : ℕ) (Λ : ParameterMatrix) (b : ℂ) :
    Measurable (standardizedLinear n Λ b) := by
  unfold standardizedLinear
  fun_prop

theorem integrable_exp_standardizedLinear (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) (b : ℂ) (θ : ℝ) (hθ : θ < 1) :
    Integrable (fun z => Real.exp (θ * standardizedLinear n Λ b z)) (actualRecordLaw n Λ) := by
  have hv := gaussianLinearVariance_pos Λ hΛ b
  have he : (θ / gaussianLinearVariance Λ b) * gaussianLinearVariance Λ b = θ :=
    div_mul_cancel₀ θ hv.ne'
  apply (integrable_actualRecordLaw_iff n hn Λ hΛ _).mpr
  have hi := integrable_classicalLinearMGF n Λ hΛ b
    (t := θ / gaussianLinearVariance Λ b) (by rwa [he])
  convert hi using 1
  funext z
  unfold classicalLinearMGF standardizedLinear
  congr 2
  ring

theorem mgf_standardizedLinear (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) (b : ℂ) (θ : ℝ) (hθ : θ < 1) :
    mgf (standardizedLinear n Λ b) (actualRecordLaw n Λ) θ = ((1-θ)⁻¹)^n := by
  have hv := gaussianLinearVariance_pos Λ hΛ b
  have he : (θ / gaussianLinearVariance Λ b) * gaussianLinearVariance Λ b = θ :=
    div_mul_cancel₀ θ hv.ne'
  have hm := integral_classicalLinearMGF n Λ hΛ b
    (t := θ / gaussianLinearVariance Λ b) (by rwa [he])
  rw [he] at hm
  rw [mgf, integral_actualRecordLaw n hn Λ hΛ]
  convert hm using 1
  congr 1
  funext z
  unfold classicalLinearMGF standardizedLinear
  congr 2
  ring

def Score.standardized (M : Score) (n : ℕ) (Λ : ParameterMatrix) (z : Records n) : ℝ :=
  (n : ℝ)*M.value (empiricalGram n z)/M.value (componentParameters Λ)

theorem Score.standardized_factorization (M : Score) (hM : M.psd)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) :
    M.standardized n Λ = fun z =>
      (M.mA * gaussianLinearVariance Λ M.factor / M.value (componentParameters Λ)) *
        standardizedLinear n Λ M.factor z +
      (M.residue * bobVariance Λ / M.value (componentParameters Λ)) *
        standardizedSixEnergy n Λ 1 z := by
  funext z
  unfold Score.standardized
  rw [M.empirical_factorization hM]
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hv : gaussianLinearVariance Λ M.factor ≠ 0 := (gaussianLinearVariance_pos Λ hΛ _).ne'
  have hb : bobVariance Λ ≠ 0 := (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)).ne'
  simp only [standardizedLinear, standardizedSixEnergy, sixRecord, sixForm,
    componentParameters, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp

/-- Integrable exponential moments and the conservative Gamma MGF bound, derived
from exact moments of the actual optical component density. -/
theorem Score.actual_mgf_bound (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) (θ : ℝ) (hθ : θ < 1) :
    Integrable (fun z => Real.exp (θ * M.standardized n Λ z)) (actualRecordLaw n Λ) ∧
    mgf (M.standardized n Λ) (actualRecordLaw n Λ) θ ≤ ((1-θ)⁻¹)^n := by
  have hmu := M.mean_pos hM hne Λ hΛ
  let a := M.mA * gaussianLinearVariance Λ M.factor / M.value (componentParameters Λ)
  let b := M.residue * bobVariance Λ / M.value (componentParameters Λ)
  have ha : 0 ≤ a := div_nonneg
    (mul_nonneg hM.1 (gaussianLinearVariance_pos Λ hΛ _).le) hmu.le
  have hb : 0 ≤ b := div_nonneg
    (mul_nonneg (M.residue_nonneg hM) (le_trans zero_le_one (bobVariance_one_le Λ hΛ))) hmu.le
  have hab : a+b=1 := by
    dsimp [a,b]
    rw [← add_div, ← M.mean_factorization hM, div_self hmu.ne']
  have hm := convex_mgf_bound (actualRecordLaw n Λ)
    (standardizedLinear n Λ M.factor) (standardizedSixEnergy n Λ 1) n
    (measurable_standardizedLinear n Λ M.factor)
    (by unfold standardizedSixEnergy sixRecord; dsimp; fun_prop)
    ha hb hab (integrable_exp_standardizedLinear n hn Λ hΛ _ θ hθ)
    (integrable_exp_standardizedSix n hn Λ hΛ 1 θ hθ)
    (mgf_standardizedLinear n hn Λ hΛ _ θ hθ)
    (mgf_standardizedSix n hn Λ hΛ 1 θ hθ)
  rw [M.standardized_factorization hM n hn Λ hΛ]
  exact hm

/-- The one-score lower tail, including semidefinite matrices and the literal
strict boundary. The sole component premise is the original optical parameter. -/
theorem Score.actual_lower_tail (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) {u : ℝ} (hu : 0 < u) :
    (actualRecordLaw n Λ).real {z | M.value (empiricalGram n z) <
      M.value (componentParameters Λ)*kappaMinus n u} ≤ Real.exp (-u) := by
  let := actualRecordLaw_probability n hn Λ hΛ
  have h := bounded_gamma_mgf_lower_tail (actualRecordLaw n Λ) (M.standardized n Λ) n hn hu
    (fun θ hθ => (M.actual_mgf_bound hM hne n hn Λ hΛ θ hθ).1)
    (fun θ hθ => (M.actual_mgf_bound hM hne n hn Λ hΛ θ hθ).2)
  have hmu := M.mean_pos hM hne Λ hΛ
  have he : {z | M.value (empiricalGram n z) < M.value (componentParameters Λ)*kappaMinus n u} =
      {z | M.standardized n Λ z - (n : ℝ) < -Real.sqrt (2*(n : ℝ)*u)} := by
    ext z
    have hi := lower_confidence_band_iff n hn hu.le hmu (x := (n : ℝ)*M.value (empiricalGram n z))
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
    simpa only [Set.mem_ofPred_eq, mul_div_cancel_left₀ _ hn0,
      mul_comm (kappaMinus n u), Score.standardized] using hi
  rwa [he]

/-- The corresponding honest upper tail; no conditioning on decoding is used. -/
theorem Score.actual_upper_tail (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1-Λ*Λ.conjTranspose).PosDef) {u : ℝ} (hu : 0 < u) :
    (actualRecordLaw n Λ).real {z | M.value (componentParameters Λ)*kappaPlus n u <
      M.value (empiricalGram n z)} ≤ Real.exp (-u) := by
  let := actualRecordLaw_probability n hn Λ hΛ
  have h := bounded_gamma_mgf_upper_tail (actualRecordLaw n Λ) (M.standardized n Λ) n hn hu
    (fun θ hθ => (M.actual_mgf_bound hM hne n hn Λ hΛ θ hθ).1)
    (fun θ hθ => (M.actual_mgf_bound hM hne n hn Λ hΛ θ hθ).2)
  have hmu := M.mean_pos hM hne Λ hΛ
  have he : {z | M.value (componentParameters Λ)*kappaPlus n u < M.value (empiricalGram n z)} =
      {z | Real.sqrt (2*(n : ℝ)*u)+u < M.standardized n Λ z - (n : ℝ)} := by
    ext z
    have hi := upper_confidence_band_iff n hn hu.le hmu (x := (n : ℝ)*M.value (empiricalGram n z))
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
    simpa only [Set.mem_ofPred_eq, mul_div_cancel_left₀ _ hn0,
      mul_comm (kappaPlus n u), Score.standardized] using hi
  rwa [he]

/-- Outside the closed score region, the actual accepted component mass is at
most exp(-u), with no six-statistic union factor and no accepted normalization. -/
theorem Score.actual_false_acceptance (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (n : ℕ) {u : ℝ} (hu : 0 < u) (hun : u < (n : ℝ)/2) (A B tau : ℝ)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ M.region n u tau) :
    (actualRecordLaw n Λ).real (M.acceptance n A B tau) ≤ Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  let := actualRecordLaw_probability n hn Λ hΛ
  apply (measureReal_mono (show M.acceptance n A B tau ⊆
      {z | M.value (empiricalGram n z) < M.value (componentParameters Λ)*kappaMinus n u} from ?_)).trans
    (M.actual_lower_tail hM hne n hn Λ hΛ hu)
  intro z hz
  apply M.outside_region_lower_event hu hun (componentParameters_mem_physical Λ hΛ) hout
  rw [empiricalGram_eq_reconciliation]
  exact hz.2.2

theorem Score.actual_accepted_trace_bound (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (n : ℕ) {u : ℝ} (hu : 0 < u) (hun : u < (n : ℝ)/2) (A B tau : ℝ)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ M.region n u tau) :
    (∫ z, realTrace (componentDensity n (M.acceptance n A B tau) Λ z) ∂recordMeasure n) ≤
      Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  rw [← actualRecordLaw_real_eq_acceptedTrace n hn Λ hΛ (M.measurableSet_acceptance n A B tau)]
  exact M.actual_false_acceptance hM hne n hu hun A B tau Λ hΛ hout

end CVQKD.HolevoScore

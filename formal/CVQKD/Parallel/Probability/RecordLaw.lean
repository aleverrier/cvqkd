import CVQKD.Components.ClassicalLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The probability law is defined by tracing the original unaccepted component
against the original record measure. Its Gaussian density is a proved identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory ProbabilityTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- The actual record law, before acceptance and without renormalization. -/
def actualRecordLaw (n : ℕ) (Λ : ParameterMatrix) : Measure (Records n) :=
  (recordMeasure n).withDensity
    (fun z => ENNReal.ofReal (realTrace (componentDensity n Set.univ Λ z)))

/-- Gaussian density identification follows from the original optical trace theorem. -/
theorem actualRecordLaw_eq_classical (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    actualRecordLaw n Λ = (recordMeasure n).withDensity
      (fun z => ENNReal.ofReal (classicalDensity n Λ z)) := by
  unfold actualRecordLaw
  simp_rw [componentDensity_trace_eq_classicalDensity n hn Λ hΛ]

theorem continuous_classicalDensity_records (n : ℕ) (Λ : ParameterMatrix) :
    Continuous (classicalDensity n Λ) := by
  unfold classicalDensity gaussianDensity
  fun_prop

/-- Normalization of the actual law under only the original component premise. -/
theorem actualRecordLaw_probability (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : IsProbabilityMeasure (actualRecordLaw n Λ) := by
  have hi : Integrable (classicalDensity n Λ) (recordMeasure n) := by
    have h := traceCLM.integrable_comp
      (componentDensity_integrable_records n MeasurableSet.univ Λ)
    change Integrable (fun z => realTrace (componentDensity n Set.univ Λ z)) (recordMeasure n) at h
    simpa only [componentDensity_trace_eq_classicalDensity n hn Λ hΛ] using h
  have hnorm : (∫ z, classicalDensity n Λ z ∂recordMeasure n) = 1 := by
    simpa only [componentDensity_trace_eq_classicalDensity n hn Λ hΛ] using
      componentDensity_univ_integral_trace n hn Λ hΛ
  constructor
  rw [actualRecordLaw_eq_classical n hn Λ hΛ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun z => (classicalDensity_positive n Λ hΛ z).le)),
    hnorm, ENNReal.ofReal_one]

/-- The exact change between law integrability and the original trace-density integral. -/
theorem integrable_actualRecordLaw_iff (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (f : Records n → ℝ) :
    Integrable f (actualRecordLaw n Λ) ↔
      Integrable (fun z => f z * classicalDensity n Λ z) (recordMeasure n) := by
  rw [actualRecordLaw_eq_classical n hn Λ hΛ]
  have h := integrable_withDensity_iff_integrable_smul'
    (continuous_classicalDensity_records n Λ).measurable.ennreal_ofReal
    (ae_of_all (recordMeasure n) (fun z => ENNReal.ofReal_lt_top)) (g := f)
  simpa only [ENNReal.toReal_ofReal (classicalDensity_positive n Λ hΛ _).le,
    smul_eq_mul, mul_comm] using h

/-- Integrating against the actual law retains the literal original record measure. -/
theorem integral_actualRecordLaw (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (f : Records n → ℝ) :
    (∫ z, f z ∂actualRecordLaw n Λ) =
      ∫ z, f z * classicalDensity n Λ z ∂recordMeasure n := by
  rw [actualRecordLaw_eq_classical n hn Λ hΛ]
  have h := integral_withDensity_eq_integral_toReal_smul
    (continuous_classicalDensity_records n Λ).measurable.ennreal_ofReal
    (ae_of_all (recordMeasure n) (fun z => ENNReal.ofReal_lt_top)) f
  simpa only [ENNReal.toReal_ofReal (classicalDensity_positive n Λ hΛ _).le,
    smul_eq_mul, mul_comm] using h

/-- Actual passing probability is exactly the trace mass of the original accepted
component density. The accepted state is not normalized. -/
theorem actualRecordLaw_real_eq_acceptedTrace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {A : Set (Records n)} (hA : MeasurableSet A) :
    (actualRecordLaw n Λ).real A =
      ∫ z, realTrace (componentDensity n A Λ z) ∂recordMeasure n := by
  classical
  calc
    _ = ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂actualRecordLaw n Λ := by
      rw [integral_indicator hA]
      simp
    _ = ∫ z, A.indicator (fun _ => (1 : ℝ)) z * classicalDensity n Λ z
        ∂recordMeasure n := integral_actualRecordLaw n hn Λ hΛ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      have h := componentDensity_trace_eq_classicalDensity n hn Λ hΛ z
      by_cases hz : z ∈ A
      · simpa only [Set.indicator_of_mem hz, one_mul, componentDensity, acceptedDensity,
          Set.indicator_of_mem hz, Set.indicator_univ] using h.symm
      · simp only [zero_mul, componentDensity, acceptedDensity,
          Set.indicator_of_notMem hz, map_zero]

end CVQKD.Parallel.Probability

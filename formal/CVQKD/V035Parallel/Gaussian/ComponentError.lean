import CVQKD.HolevoScore.Certificate

/-!
# Pointwise v0.35 Gaussian component error

This leaf records the two *different* analytic branches behind the maximum in
Appendix `proof-02-gaussian`, Lemma `gaussian-component`.  For a retained optical
parameter, the already proved ordered-filter disturbance is at most `2 exp (-t)`.
For an excluded optical parameter, the witness is zero and its squared error is
exactly the unnormalised accepted mass under the actual optical record law; the
proved quadratic lower tail bounds this mass by `exp (-u)`.

All results are pointwise in every admissible original optical parameter.  There
is no almost-everywhere exceptional parameter set, no assumed Gaussian law, no
independence premise and no normalized accepted state.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035Parallel.Gaussian
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.TraceClass
  CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Amplitude
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Integration CVQKD.Operator
  CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

/-- The retained branch uses the actual ordered-filter estimate and restriction
of its squared error to the unchanged acceptance event. -/
theorem selectedAmplitude_error_retained
    (M : Score) (n : ℕ) (hn : 0 < n) (t u A B tau : ℝ)
    (ht : 0 < t) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hin : componentParameters Λ ∈ M.region n u tau) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
      2 * Real.exp (-t) := by
  have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t)
      (conditionalThreshold n Λ t) :=
    ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
  obtain ⟨hw, he⟩ := filteredAmplitude_error n hn Λ hΛ ht
  have hv₀ := acceptedAmplitude_memLp n MeasurableSet.univ (componentVector n Λ)
  have h := indicator_sq_error_integral_le (M.measurableSet_acceptance n A B tau) hv₀ hw
  have heq : componentAmplitude n (M.acceptance n A B tau) Λ =
      (M.acceptance n A B tau).indicator (componentAmplitude n Set.univ Λ) := by
    simp only [componentAmplitude, acceptedAmplitude, Set.indicator_univ]
  simp only [CVQKD.HolevoScore.selectedAmplitude, if_pos hin, if_pos hv, heq]
  exact h.trans he

/-- On an excluded component, the squared amplitude error is *exactly* the
actual accepted probability, before any upper bound or normalization. -/
theorem selectedAmplitude_error_excluded_eq_mass
    (M : Score) (n : ℕ) (hn : 0 < n) (t u A B tau : ℝ)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ M.region n u tau) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) =
      (actualRecordLaw n Λ).real (M.acceptance n A B tau) := by
  simp only [CVQKD.HolevoScore.selectedAmplitude, if_neg hout, sub_zero]
  rw [actualRecordLaw_real_eq_acceptedTrace n hn Λ hΛ (M.measurableSet_acceptance n A B tau)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← componentAmplitude_density, rankOneHermitian_trace]

/-- The excluded branch is discharged by the actual optical quadratic-score
lower tail.  In particular there is no six-statistic union factor. -/
theorem selectedAmplitude_error_excluded
    (M : Score) (hM : M.psd) (hne : 0 < M.mA + M.mB)
    (n : ℕ) (t u A B tau : ℝ) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ M.region n u tau) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
      Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  rw [selectedAmplitude_error_excluded_eq_mass M n hn t u A B tau Λ hΛ hout]
  exact M.actual_false_acceptance hM hne n hu hun A B tau Λ hΛ hout

/-- The component-error maximum is a genuine case split on the physical
confidence region, combining filtered disturbance and actual exclusion mass.
The statement is pointwise in every original admissible optical parameter. -/
theorem selectedAmplitude_error_pointwise
    (M : Score) (hM : M.psd) (hne : 0 < M.mA + M.mB)
    (n : ℕ) (t u A B tau : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
      max (2 * Real.exp (-t)) (Real.exp (-u)) := by
  by_cases hin : componentParameters Λ ∈ M.region n u tau
  · have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
    exact (selectedAmplitude_error_retained M n hn t u A B tau ht Λ hΛ hin).trans
      (le_max_left _ _)
  · exact (selectedAmplitude_error_excluded M hM hne n t u A B tau hu hun Λ hΛ hin).trans
      (le_max_right _ _)

/-- The pointwise estimate gives the existing averaged certificate interface,
with the original normalized Gaussian parameter measure and its full support. -/
theorem selectedAmplitude_error_ae
    (M : Score) (hM : M.psd) (hne : 0 < M.mA + M.mB)
    (n : ℕ) {η : ℝ} (hη1 : η < 1) (t u A B tau : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
        CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
        CVQKD.HolevoScore.componentError t u := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  exact selectedAmplitude_error_pointwise M hM hne n t u A B tau ht hu hun Λ hΛ

end CVQKD.V035Parallel.Gaussian

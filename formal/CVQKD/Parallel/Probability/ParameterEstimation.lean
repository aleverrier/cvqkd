import CVQKD.Parallel.Probability.RecordLaw
import CVQKD.Parallel.Probability.GaussianSixForms
import CVQKD.Parallel.Probability.GammaTails
import CVQKD.Parallel.Probability.ConfidenceTopology

/-! False acceptance for the original Gaussian comparison components. The six
MGFs are derived from their actual trace density. The union bound does not
assume independence between statistics, and acceptance is never normalized. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory ProbabilityTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- Exact integrability of every six-statistic exponential moment in the actual law. -/
theorem integrable_actualSix_exp (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    Integrable (fun z => Real.exp (t * ‖sixRecord n j z‖ ^ 2)) (actualRecordLaw n Λ) :=
  (integrable_actualRecordLaw_iff n hn Λ hΛ _).mpr (integrable_classicalSixMGF n Λ hΛ j ht)

/-- Exact MGF of each literal norm statistic; there is no independence premise. -/
theorem mgf_actualSix (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    mgf (fun z => ‖sixRecord n j z‖ ^ 2) (actualRecordLaw n Λ) t =
      ((1 - t * sixForm j (componentParameters Λ))⁻¹) ^ n := by
  rw [mgf, integral_actualRecordLaw n hn Λ hΛ]
  exact integral_classicalSixMGF n Λ hΛ j ht

/-- The literal squared norm divided by its actual one-copy variance. -/
def standardizedSixEnergy (n : ℕ) (Λ : ParameterMatrix) (j : Fin 6) (z : Records n) : ℝ :=
  ‖sixRecord n j z‖ ^ 2 / sixForm j (componentParameters Λ)

theorem integrable_exp_standardizedSix (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) (θ : ℝ) (hθ : θ < 1) :
    Integrable (fun z => Real.exp (θ * standardizedSixEnergy n Λ j z)) (actualRecordLaw n Λ) := by
  have hv := sixForm_component_pos Λ hΛ j
  have he : (θ / sixForm j (componentParameters Λ)) * sixForm j (componentParameters Λ) = θ :=
    div_mul_cancel₀ θ hv.ne'
  have hi := integrable_actualSix_exp n hn Λ hΛ j (t := θ / sixForm j (componentParameters Λ))
    (by rwa [he])
  convert hi using 1
  funext z
  congr 1
  unfold standardizedSixEnergy
  ring

theorem mgf_standardizedSix (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) (θ : ℝ) (hθ : θ < 1) :
    mgf (standardizedSixEnergy n Λ j) (actualRecordLaw n Λ) θ = ((1 - θ)⁻¹) ^ n := by
  have hv := sixForm_component_pos Λ hΛ j
  have he : (θ / sixForm j (componentParameters Λ)) * sixForm j (componentParameters Λ) = θ :=
    div_mul_cancel₀ θ hv.ne'
  have hm := mgf_actualSix n hn Λ hΛ j (t := θ / sixForm j (componentParameters Λ))
    (by rwa [he])
  rw [he] at hm
  unfold mgf at hm ⊢
  convert hm using 1
  congr 1
  funext z
  unfold standardizedSixEnergy
  ring

/-- The exact upper manuscript band fails with probability at most exp(-u). -/
theorem actualSix_upper_band_tail (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) :
    (actualRecordLaw n Λ).real {z | kappaPlus n u * sixForm j (componentParameters Λ) <
      sixForm j (empiricalGram n z)} ≤ Real.exp (-u) := by
  let := actualRecordLaw_probability n hn Λ hΛ
  have h := gamma_mgf_upper_tail (actualRecordLaw n Λ) (standardizedSixEnergy n Λ j) n hn hu
    (integrable_exp_standardizedSix n hn Λ hΛ j) (mgf_standardizedSix n hn Λ hΛ j)
  have he : {z | kappaPlus n u * sixForm j (componentParameters Λ) <
      sixForm j (empiricalGram n z)} =
      {z | Real.sqrt (2 * (n : ℝ) * u) + u < standardizedSixEnergy n Λ j z - (n : ℝ)} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sixForm_empiricalGram]
    exact upper_confidence_band_iff n hn hu.le (sixForm_component_pos Λ hΛ j)
  rwa [he]

/-- The exact lower manuscript band fails with probability at most exp(-u). -/
theorem actualSix_lower_band_tail (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) :
    (actualRecordLaw n Λ).real {z | sixForm j (empiricalGram n z) <
      kappaMinus n u * sixForm j (componentParameters Λ)} ≤ Real.exp (-u) := by
  let := actualRecordLaw_probability n hn Λ hΛ
  have h := gamma_mgf_lower_tail (actualRecordLaw n Λ) (standardizedSixEnergy n Λ j) n hn hu
    (integrable_exp_standardizedSix n hn Λ hΛ j) (mgf_standardizedSix n hn Λ hΛ j)
  have he : {z | sixForm j (empiricalGram n z) <
      kappaMinus n u * sixForm j (componentParameters Λ)} =
      {z | standardizedSixEnergy n Λ j z - (n : ℝ) < -Real.sqrt (2 * (n : ℝ) * u)} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sixForm_empiricalGram]
    exact lower_confidence_band_iff n hn hu.le (sixForm_component_pos Λ hΛ j)
  rwa [he]

/-- Actual comparison-component false acceptance. The sole statistical input is
the previously proved MGF of the original density; no independence of the six
statistics, Gaussian attack hypothesis, or accepted-state normalization occurs. -/
theorem actual_false_acceptance_bound (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hun : u < (n : ℝ) / 2) (lo hi : Fin 4 → ℝ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ confidenceSet n u lo hi) :
    (actualRecordLaw n Λ).real (gramAcceptance n lo hi) ≤ 12 * Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  let := actualRecordLaw_probability n hn Λ hΛ
  let lower : Fin 6 → Set (Records n) := fun j =>
    {z | sixForm j (empiricalGram n z) < kappaMinus n u * sixForm j (componentParameters Λ)}
  let upper : Fin 6 → Set (Records n) := fun j =>
    {z | kappaPlus n u * sixForm j (componentParameters Λ) < sixForm j (empiricalGram n z)}
  have hsub : gramAcceptance n lo hi ⊆ ⋃ j : Fin 6, lower j ∪ upper j := by
    intro z hz
    obtain ⟨j, hj⟩ := acceptance_forces_bad_band n u lo hi (componentParameters Λ)
      (componentParameters_mem_physical Λ hΛ) hout z hz
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  calc
    _ ≤ (actualRecordLaw n Λ).real (⋃ j : Fin 6, lower j ∪ upper j) :=
      measureReal_mono hsub
    _ ≤ ∑ j : Fin 6, (actualRecordLaw n Λ).real (lower j ∪ upper j) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin 6, (Real.exp (-u) + Real.exp (-u)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (measureReal_union_le (lower j) (upper j)).trans (add_le_add
        (actualSix_lower_band_tail n hn hu Λ hΛ j) (actualSix_upper_band_tail n hn hu Λ hΛ j))
    _ = 12 * Real.exp (-u) := by simp; ring

/-- Literal trace-integral form required for comparison-component clipping.
This is the original accepted component density over the original record measure. -/
theorem actual_accepted_component_trace_bound (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hun : u < (n : ℝ) / 2) (lo hi : Fin 4 → ℝ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ confidenceSet n u lo hi) :
    (∫ z, realTrace (componentDensity n (gramAcceptance n lo hi) Λ z) ∂recordMeasure n) ≤
      12 * Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  rw [← actualRecordLaw_real_eq_acceptedTrace n hn Λ hΛ (measurableSet_gramAcceptance n lo hi)]
  exact actual_false_acceptance_bound n hu hun lo hi Λ hΛ hout

end CVQKD.Parallel.Probability

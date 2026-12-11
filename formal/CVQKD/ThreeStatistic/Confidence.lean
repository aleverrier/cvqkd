import CVQKD.ThreeStatistic.ConfidenceCore
import CVQKD.Parallel.Probability.ParameterEstimation

noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder CVQKD.Resolution
open MeasureTheory ProbabilityTheory Set
namespace CVQKD.ThreeStatistic
open CVQKD.Parallel.Probability CVQKD.Components CVQKD.VirtualSymmetry
  CVQKD.Heterodyne CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- The only three measured quantities, with the unchanged X-dagger-Y convention. -/
def empiricalGram3 (n : ℕ) (z : Records n) : Fin 3 → ℝ :=
  measured (empiricalGram n z)

def gramAcceptance3 (n : ℕ) (lo hi : Fin 3 → ℝ) : Set (Records n) :=
  empiricalGram3 n ⁻¹' Set.Icc lo hi

theorem continuous_empiricalGram3 (n : ℕ) : Continuous (empiricalGram3 n) :=
  continuous_measured.comp (continuous_empiricalGram n)

theorem measurableSet_gramAcceptance3 (n : ℕ) (lo hi : Fin 3 → ℝ) :
    MeasurableSet (gramAcceptance3 n lo hi) :=
  (isClosed_Icc.preimage (continuous_empiricalGram3 n)).measurableSet

theorem measurableSet_component_mem_confidence3 (n : ℕ) (u : ℝ) (lo hi : Fin 3 → ℝ) :
    MeasurableSet {Λ : ParameterMatrix | componentParameters Λ ∈ confidenceSet3 n u lo hi} :=
  (measurableSet_confidenceSet3 n u lo hi).preimage measurable_componentParameters

theorem acceptance3_forces_bad_band (n : ℕ) (u : ℝ) (lo hi : Fin 3 → ℝ)
    (g : Fin 4 → ℝ) (hg : g ∈ physicalParameters)
    (hout : g ∉ confidenceSet3 n u lo hi) (z : Records n)
    (hz : z ∈ gramAcceptance3 n lo hi) :
    ∃ j : Fin 4,
      fourForm j (empiricalGram3 n z) < kappaMinus n u * fourForm j (measured g) ∨
      kappaPlus n u * fourForm j (measured g) < fourForm j (empiricalGram3 n z) := by
  by_contra h
  push Not at h
  exact hout ⟨hg, empiricalGram3 n z, hz, h⟩

/-- Exact same actual Gaussian laws restricted to X,Y,X+Y,X-Y. -/
theorem actualFour_upper_band_tail (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 4) :
    (actualRecordLaw n Λ).real {z | kappaPlus n u * fourForm j (measured (componentParameters Λ)) <
      fourForm j (empiricalGram3 n z)} ≤ Real.exp (-u) := by
  simpa only [empiricalGram3, fourForm_measured] using
    actualSix_upper_band_tail n hn hu Λ hΛ (j.castLE (by decide))

theorem actualFour_lower_band_tail (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 4) :
    (actualRecordLaw n Λ).real {z | fourForm j (empiricalGram3 n z) <
      kappaMinus n u * fourForm j (measured (componentParameters Λ))} ≤ Real.exp (-u) := by
  simpa only [empiricalGram3, fourForm_measured] using
    actualSix_lower_band_tail n hn hu Λ hΛ (j.castLE (by decide))

/-- Actual comparison-component false acceptance. The sole statistical input is
the previously proved MGF of the original density; no independence of the four
statistics, Gaussian attack hypothesis, or accepted-state normalization occurs. -/
theorem actual_false_acceptance_bound3 (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hun : u < (n : ℝ) / 2) (lo hi : Fin 3 → ℝ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ confidenceSet3 n u lo hi) :
    (actualRecordLaw n Λ).real (gramAcceptance3 n lo hi) ≤ 8 * Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  let := actualRecordLaw_probability n hn Λ hΛ
  let lower : Fin 4 → Set (Records n) := fun j =>
    {z | fourForm j (empiricalGram3 n z) < kappaMinus n u * fourForm j (measured (componentParameters Λ))}
  let upper : Fin 4 → Set (Records n) := fun j =>
    {z | kappaPlus n u * fourForm j (measured (componentParameters Λ)) < fourForm j (empiricalGram3 n z)}
  have hsub : gramAcceptance3 n lo hi ⊆ ⋃ j : Fin 4, lower j ∪ upper j := by
    intro z hz
    obtain ⟨j, hj⟩ := acceptance3_forces_bad_band n u lo hi (componentParameters Λ)
      (componentParameters_mem_physical Λ hΛ) hout z hz
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  calc
    _ ≤ (actualRecordLaw n Λ).real (⋃ j : Fin 4, lower j ∪ upper j) :=
      measureReal_mono hsub
    _ ≤ ∑ j : Fin 4, (actualRecordLaw n Λ).real (lower j ∪ upper j) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin 4, (Real.exp (-u) + Real.exp (-u)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (measureReal_union_le (lower j) (upper j)).trans (add_le_add
        (actualFour_lower_band_tail n hn hu Λ hΛ j) (actualFour_upper_band_tail n hn hu Λ hΛ j))
    _ = 8 * Real.exp (-u) := by simp; ring

/-- Literal trace-integral form required for comparison-component clipping.
This is the original accepted component density over the original record measure. -/
theorem actual_accepted_component_trace_bound3 (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hun : u < (n : ℝ) / 2) (lo hi : Fin 3 → ℝ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ confidenceSet3 n u lo hi) :
    (∫ z, realTrace (componentDensity n (gramAcceptance3 n lo hi) Λ z) ∂recordMeasure n) ≤
      8 * Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  rw [← actualRecordLaw_real_eq_acceptedTrace n hn Λ hΛ (measurableSet_gramAcceptance3 n lo hi)]
  exact actual_false_acceptance_bound3 n hu hun lo hi Λ hΛ hout

end CVQKD.ThreeStatistic

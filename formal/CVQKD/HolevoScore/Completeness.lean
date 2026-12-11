import CVQKD.HolevoScore.Reconstruction
import CVQKD.HolevoScore.Concentration

/-! Honest statistical completeness under the original optical record law.
The probability law is never conditioned on successful decoding. Decoder error
is kept as a separate unconditional event on Bob's passing branch. -/
noncomputable section
open scoped BigOperators ComplexOrder
open MeasureTheory Set
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability
  CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock

namespace Protocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : Protocol n m r q F)

/-- Failure of the actual energy and upper-score tests with the correct target.
This definition contains no decoder-success condition. -/
def statisticalFailure (z : RawTargets n) (p : Outcome n × Outcome n) : Prop :=
  ¬(P.bobAccept p.2 ∧ P.certifiedAccept p.1 (announce n P.divisible q z p.2) z)

/-- Unconditional decoder failure or incorrect output on Bob's passing branch. -/
def decodingFailure (z : RawTargets n) (p : Outcome n × Outcome n) : Prop :=
  P.bobAccept p.2 ∧ P.guess z p ≠ some z

theorem measurableSet_statisticalFailure (z : RawTargets n) :
    MeasurableSet {p | P.statisticalFailure z p} :=
  ((P.measurableSet_bobAccept.preimage measurable_snd).inter
    (P.measurableSet_actualCertified z z)).compl

theorem measurableSet_decodingFailure (z : RawTargets n) :
    MeasurableSet {p | P.decodingFailure z p} :=
  (P.measurableSet_bobAccept.preimage measurable_snd).inter
    (((measurableSet_singleton (some z)).preimage (P.measurable_guess z)).compl)

/-- Deterministic rejection inclusion before imposing a Gaussian law. -/
theorem statisticalFailure_subset (z : RawTargets n) (g : Fin 4 → ℝ) (v : ℝ)
    (htau : P.score.value g * kappaPlus n v +
      P.score.reconstructionAllowance q P.A P.B ≤ P.tau) :
    {p | P.statisticalFailure z p} ⊆
      ({p | P.score.value g * kappaPlus n v <
          P.score.value (CVQKD.Parallel.Probability.empiricalGram n p)} ∪
        {p | P.A < ‖p.1‖^2/n}) ∪ {p | P.B < ‖p.2‖^2/n} := by
  intro p hp
  by_cases hA : ‖p.1‖^2/n ≤ P.A
  · by_cases hB : ‖p.2‖^2/n ≤ P.B
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr P.n_pos
      have hBob : P.bobAccept p.2 := by
        simpa only [bobAccept, mul_comm] using (div_le_iff₀ hnR).mp hB
      have hgap := (P.upperScore_gap z p.1 p.2 hA hBob).2
      have hscore : P.score.value g * kappaPlus n v <
          P.score.value (CVQKD.Parallel.Probability.empiricalGram n p) := by
        by_contra! hs
        rw [empiricalGram_eq_reconciliation] at hs
        apply hp
        exact ⟨hBob, hA, by linarith⟩
      exact Or.inl (Or.inl hscore)
    · exact Or.inr (lt_of_not_ge hB)
  · exact Or.inl (Or.inr (lt_of_not_ge hA))

/-- Every actual rejection is either a statistical failure with the correct
reconstruction or an unconditional decoding failure. This holds for every seed. -/
theorem rejection_subset (z : RawTargets n) (f : F) :
    {p | ¬P.accepted z f p} ⊆
      {p | P.decodingFailure z p} ∪ {p | P.statisticalFailure z p} := by
  intro p hp
  by_cases hs : P.statisticalFailure z p
  · exact Or.inr hs
  · have hstat : P.bobAccept p.2 ∧
        P.certifiedAccept p.1 (announce n P.divisible q z p.2) z := not_not.mp hs
    refine Or.inl ⟨hstat.1, ?_⟩
    intro hg
    apply hp
    exact (P.goodAccepted_iff z f p).mp ⟨hstat.1, hg, hstat.2⟩ |>.1

/-- Honest statistical failure from exact optical tails, without conditioning on
raw-target recovery. Energy-cap thresholds may exceed their Gamma bands. -/
theorem actual_statistical_completeness (z : RawTargets n)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    {v uA uB : ℝ} (hv : 0 < v) (huA : 0 < uA) (huB : 0 < uB)
    (hA : kappaPlus n uA * aliceVariance Λ ≤ P.A)
    (hB : kappaPlus n uB * bobVariance Λ ≤ P.B)
    (htau : P.score.value (componentParameters Λ) * kappaPlus n v +
      P.score.reconstructionAllowance q P.A P.B ≤ P.tau) :
    (actualRecordLaw n Λ).real {p | P.statisticalFailure z p} ≤
      Real.exp (-v) + Real.exp (-uA) + Real.exp (-uB) := by
  let := actualRecordLaw_probability n P.n_pos Λ hΛ
  have hscore := P.score.actual_upper_tail P.score_psd P.score_nonzero n P.n_pos Λ hΛ hv
  have hAlice : (actualRecordLaw n Λ).real {p | P.A < ‖p.1‖^2/n} ≤ Real.exp (-uA) := by
    apply (measureReal_mono (show {p : Outcome n × Outcome n | P.A < ‖p.1‖^2/n} ⊆
      {p | kappaPlus n uA * sixForm 0 (componentParameters Λ) <
        sixForm 0 (CVQKD.Parallel.Probability.empiricalGram n p)} from ?_)).trans
      (actualSix_upper_band_tail n P.n_pos huA Λ hΛ 0)
    intro p hp
    exact hA.trans_lt hp
  have hBob : (actualRecordLaw n Λ).real {p | P.B < ‖p.2‖^2/n} ≤ Real.exp (-uB) := by
    apply (measureReal_mono (show {p : Outcome n × Outcome n | P.B < ‖p.2‖^2/n} ⊆
      {p | kappaPlus n uB * sixForm 1 (componentParameters Λ) <
        sixForm 1 (CVQKD.Parallel.Probability.empiricalGram n p)} from ?_)).trans
      (actualSix_upper_band_tail n P.n_pos huB Λ hΛ 1)
    intro p hp
    exact hB.trans_lt hp
  calc
    _ ≤ (actualRecordLaw n Λ).real
        (({p | P.score.value (componentParameters Λ)*kappaPlus n v <
            P.score.value (CVQKD.Parallel.Probability.empiricalGram n p)} ∪
          {p | P.A < ‖p.1‖^2/n}) ∪ {p | P.B < ‖p.2‖^2/n}) :=
      measureReal_mono (P.statisticalFailure_subset z (componentParameters Λ) v htau)
    _ ≤ ((actualRecordLaw n Λ).real
          {p | P.score.value (componentParameters Λ)*kappaPlus n v <
            P.score.value (CVQKD.Parallel.Probability.empiricalGram n p)} +
        (actualRecordLaw n Λ).real {p | P.A < ‖p.1‖^2/n}) +
        (actualRecordLaw n Λ).real {p | P.B < ‖p.2‖^2/n} := by
      exact (measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hscore hAlice) hBob

/-- Requested benchmark form with two true-energy caps at the 49 bands. -/
theorem actual_statistical_completeness_49 (z : RawTargets n)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    {v : ℝ} (hv : 0 < v)
    (hA : kappaPlus n 49 * aliceVariance Λ ≤ P.A)
    (hB : kappaPlus n 49 * bobVariance Λ ≤ P.B)
    (htau : P.score.value (componentParameters Λ) * kappaPlus n v +
      P.score.reconstructionAllowance q P.A P.B ≤ P.tau) :
    (actualRecordLaw n Λ).real {p | P.statisticalFailure z p} ≤
      Real.exp (-v) + 2 * Real.exp (-49) := by
  have h := P.actual_statistical_completeness z Λ hΛ hv
    (by norm_num : (0 : ℝ) < 49) (by norm_num : (0 : ℝ) < 49) hA hB htau
  linarith

/-- Actual protocol rejection, keeping the unconditional decoding contribution
separate. Correct guesses pass every verification seed automatically. -/
theorem actual_rejection_bound (z : RawTargets n) (f : F)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    {v uA uB : ℝ} (hv : 0 < v) (huA : 0 < uA) (huB : 0 < uB)
    (hA : kappaPlus n uA * aliceVariance Λ ≤ P.A)
    (hB : kappaPlus n uB * bobVariance Λ ≤ P.B)
    (htau : P.score.value (componentParameters Λ) * kappaPlus n v +
      P.score.reconstructionAllowance q P.A P.B ≤ P.tau) :
    (actualRecordLaw n Λ).real {p | ¬P.accepted z f p} ≤
      (actualRecordLaw n Λ).real {p | P.decodingFailure z p} +
        Real.exp (-v) + Real.exp (-uA) + Real.exp (-uB) := by
  let := actualRecordLaw_probability n P.n_pos Λ hΛ
  have h := (measureReal_mono (μ := actualRecordLaw n Λ) (P.rejection_subset z f)).trans
    (measureReal_union_le _ _)
  have hs := P.actual_statistical_completeness z Λ hΛ hv huA huB hA hB htau
  linarith

/-- Benchmark rejection bound with p_dec measured on Bob's passing branch. -/
theorem actual_rejection_bound_49 (z : RawTargets n) (f : F)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef)
    {v : ℝ} (hv : 0 < v)
    (hA : kappaPlus n 49 * aliceVariance Λ ≤ P.A)
    (hB : kappaPlus n 49 * bobVariance Λ ≤ P.B)
    (htau : P.score.value (componentParameters Λ) * kappaPlus n v +
      P.score.reconstructionAllowance q P.A P.B ≤ P.tau) :
    (actualRecordLaw n Λ).real {p | ¬P.accepted z f p} ≤
      (actualRecordLaw n Λ).real {p | P.decodingFailure z p} +
        Real.exp (-v) + 2 * Real.exp (-49) := by
  have h := P.actual_rejection_bound z f Λ hΛ hv
    (by norm_num : (0 : ℝ) < 49) (by norm_num : (0 : ℝ) < 49) hA hB htau
  linarith

end Protocol
end CVQKD.HolevoScore

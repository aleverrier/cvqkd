import CVQKD.Energy.AcceptedTruncation

/-! Specialization to the unchanged honest records X and Y. The established
real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume
identities. The output is exactly the existing acceptedDensity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def recordAcceptanceWeight (n : ℕ) (A : Set (Records n)) : Amplitudes (ABModes n) → ℝ :=
  fun α => A.indicator (fun _ => 1) ((recordAmplitudeMeasurableEquiv n).symm α)

theorem measurable_recordAcceptanceWeight (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A) :
    Measurable (recordAcceptanceWeight n A) :=
  (measurable_const.indicator hA).comp (recordAmplitudeMeasurableEquiv n).symm.measurable

theorem recordAcceptanceWeight_ball (n : ℕ) {A : Set (Records n)} {R : ℝ}
    (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R) :
    AcceptanceBallBound (ABModes n) R (recordAcceptanceWeight n A) := by
  intro α
  let z := (recordAmplitudeMeasurableEquiv n).symm α
  have hz : recordAmplitude n z.1 z.2 = α := (recordAmplitudeMeasurableEquiv n).apply_symm_apply α
  change 0 ≤ A.indicator (fun _ => (1 : ℝ)) z ∧
    A.indicator (fun _ => (1 : ℝ)) z ≤ _
  by_cases h : z ∈ A
  · have hα : α ∈ amplitudeBall (ABModes n) R := by
      change ‖α‖ ^ 2 ≤ R
      rw [← hz, recordAmplitude_norm_sq]
      exact hB z h
    simp only [Set.indicator_of_mem h, Set.indicator_of_mem hα, zero_le_one, le_refl, and_self]
  · simp only [Set.indicator_of_notMem h, le_refl, true_and]
    by_cases hα : α ∈ amplitudeBall (ABModes n) R <;> simp [hα]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Pointwise identity with the established density, including the exact π power. -/
theorem weightedDensity_record (n : ℕ) (A : Set (Records n))
    (T : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    weightedDensity (ABModes n) (recordAcceptanceWeight n A) T
      (recordAmplitude n z.1 z.2) = acceptedDensity n A T z := by
  have hz : (recordAmplitudeMeasurableEquiv n).symm (recordAmplitude n z.1 z.2) = z :=
    (recordAmplitudeMeasurableEquiv n).symm_apply_apply z
  by_cases h : z ∈ A
  · simp only [weightedDensity, recordAcceptanceWeight, hz, Set.indicator_of_mem h,
      one_mul, acceptedDensity, rawDensity, ABModes, Fintype.card_prod, Fintype.card_fin,
      mul_comm n 2]
  · simp only [weightedDensity, recordAcceptanceWeight, hz, Set.indicator_of_notMem h,
      zero_mul, zero_smul, acceptedDensity]

variable [SeparableSpace E]

/-- The exact existing X,Y accepted output satisfies the energy truncation
bound. The fixed Bob conjugation is part of the proved measure change. -/
theorem recordedTruncation_error (n : ℕ) (hn : 1 ≤ n) (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    {T : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hT : Positive T) (ht : realTrace T ≤ 1) :
    (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A (photonTruncate K T) z‖ ∂recordMeasure n) ≤
      photonBallTail (2 * n) (K + 1) R + 2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) := by
  let : NeZero n := ⟨by omega⟩
  have h := weightedTruncation_error K hR (measurable_recordAcceptanceWeight n hA)
    (recordAcceptanceWeight_ball n hB) hT ht
  rw [← (recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => ‖weightedDensity (ABModes n) (recordAcceptanceWeight n A) T α -
      weightedDensity (ABModes n) (recordAcceptanceWeight n A) (photonTruncate K T) α‖)] at h
  simpa only [weightedDensity_record, ABModes, Fintype.card_prod, Fintype.card_fin,
    mul_comm n 2, recordMeasure] using h

end CVQKD.Energy

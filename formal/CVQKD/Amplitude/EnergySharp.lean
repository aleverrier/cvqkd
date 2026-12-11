import CVQKD.Energy.RecordedTruncation

/-! Sharper accepted-output energy error by exact positive polarization.
The weighted density has multiplier a (equivalently sqrt(a) on amplitudes).
The proof applies directly to arbitrary mixed trace-class inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap

section Polarization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full difference is one symmetric cross term; the high-high block
is retained by the midpoint instead of charged as an additional error. -/
theorem truncation_midpoint_identity (T : HermitianTC H) (P : H →L[ℂ] H) :
    T - sandwichMap P T = symmetricCross T ((1 / 2 : ℝ) • (1 + P)) (1 - P) := by
  have hs : symmetricCross T ((1 / 2 : ℝ) • (1 + P)) (1 - P) =
      (1 / 2 : ℝ) • symmetricCross T (1 + P) (1 - P) := by
    change symmetricCrossBilin T ((1 / 2 : ℝ) • (1 + P)) (1 - P) =
      (1 / 2 : ℝ) • symmetricCrossBilin T (1 + P) (1 - P)
    simp only [map_smul, LinearMap.smul_apply]
  rw [hs]
  apply operator_injective
  ext v : 1
  simp only [map_sub, map_smul, symmetricCross_operator, sandwichMap_operator,
    sandwich, map_add, adjoint_one, comp_apply, sub_apply, add_apply,
    one_apply_eq_self, smul_apply]
  module

end Polarization

variable {M E : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- The original exact Gamma lower tail gives 2 sqrt(q) for every measurable
weight between zero and the observed-ball indicator, with no normalisation. -/
theorem weightedTruncation_error_sharp (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {a : Amplitudes M → ℝ} (ha : Measurable a) (hb : AcceptanceBallBound M R a)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) (ht : realTrace T ≤ 1) :
    (∫ α, ‖weightedDensity M a T α - weightedDensity M a (photonTruncate K T) α‖) ≤
      2 * Real.sqrt (photonBallTail (Fintype.card M) (K + 1) R) := by
  let P : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E := evePhotonCutoff K
  let C := 1 - P
  let A := (1 / 2 : ℝ) • (1 + P)
  have hAn : ‖A‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro v
    change ‖(1 / 2 : ℝ) • (v + P v)‖ ≤ 1 * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
    have hp := evePhotonCutoff_norm_apply_le K v
    have hn := norm_add_le v (P v)
    nlinarith
  have hAm : realTrace (sandwichMap A T) ≤ 1 := by
    have h := sandwichMap_trace_le A hT
    have hs : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
    exact (h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs hT.trace_nonneg)).trans ht
  have hi (S : HermitianTC (EveSpace (Occupation M) E)) := integrable_weightedDensity ha hb.unit S
  have hiA := traceCLM.integrable_comp (hi (sandwichMap A T))
  have hiC := traceCLM.integrable_comp (hi (sandwichMap C T))
  have hmA : (∫ α, realTrace (weightedDensity M a (sandwichMap A T) α)) ≤ 1 :=
    (integral_weightedDensity_trace_le ha hb.unit (sandwichMap_positive A hT)).trans hAm
  have hmC : (∫ α, realTrace (weightedDensity M a (sandwichMap C T) α)) ≤
      photonBallTail (Fintype.card M) (K + 1) R :=
    (integral_weighted_high_trace_le K hR ha hb hT).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (photonBallTail_nonneg _ _ _))
  have hmC0 : 0 ≤ ∫ α, realTrace (weightedDensity M a (sandwichMap C T) α) :=
    integral_nonneg (fun α => (weightedDensity_positive (fun β => (hb β).1) (sandwichMap_positive C hT) α).trace_nonneg)
  have hcross := integral_symmetricCross_norm_le volume (weightedDensityMap a)
    (fun α S hS => weightedDensity_positive (fun β => (hb β).1) hS α) hT A C hiA hiC
    (hi (symmetricCross T A C)).norm
  have he (α : Amplitudes M) : weightedDensity M a T α -
      weightedDensity M a (photonTruncate K T) α = weightedDensity M a (symmetricCross T A C) α := by
    rw [← weightedDensity_sub]
    congr 1
    exact truncation_midpoint_identity T P
  simp_rw [he]
  apply hcross.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hmA hmC0).trans (by simpa only [one_mul] using hmC)

/-- The sharper error for the literal unnormalised accepted X,Y output,
including the unchanged record conjugation and ordinary-volume measure. -/
theorem recordedTruncation_error_sharp (n : ℕ) (hn : 1 ≤ n) (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    {T : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hT : Positive T) (ht : realTrace T ≤ 1) :
    (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A (photonTruncate K T) z‖ ∂recordMeasure n) ≤
      2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) := by
  let : NeZero n := ⟨by omega⟩
  have h := weightedTruncation_error_sharp K hR (measurable_recordAcceptanceWeight n hA)
    (recordAcceptanceWeight_ball n hB) hT ht
  rw [← (recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => ‖weightedDensity (ABModes n) (recordAcceptanceWeight n A) T α -
      weightedDensity (ABModes n) (recordAcceptanceWeight n A) (photonTruncate K T) α‖)] at h
  simpa only [weightedDensity_record, ABModes, Fintype.card_prod, Fintype.card_fin,
    mul_comm n 2, recordMeasure] using h

end CVQKD.Energy

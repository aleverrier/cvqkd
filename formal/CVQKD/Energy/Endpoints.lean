import CVQKD.Energy.RecordedTruncation

/-! Complete endpoint statements for the actual energy effect and output
estimate. The separately reviewed propositions are exact aliases of these
proved statements, without an assumed truncation inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.Purification CVQKD.Fock CVQKD.Invariant CVQKD.Operator CVQKD.Heterodyne

theorem actualBallEffect :
∀ (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M],
  ∀ R : ℝ, 0 < R →
    IntegrableOn (fun α : Amplitudes M =>
      InnerProductSpace.rankOne ℂ (opticalCoherent α) (opticalCoherent α))
      (amplitudeBall M R) (opticalMeasure M) ∧
    (ballEffect M R).IsPositive ∧ ballEffect M R ≤ 1 ∧
    (∀ L : ℕ, photonBallTail (Fintype.card M) L R =
      ((Fintype.card M + L - 1).factorial : ℝ)⁻¹ *
        ∫ t in Set.Icc 0 R, Real.exp (-t) * t ^ (Fintype.card M + L - 1)) ∧
    (∀ L : ℕ, 0 ≤ photonBallTail (Fintype.card M) L R ∧
      photonBallTail (Fintype.card M) L R ≤ 1) ∧
    Antitone (fun L : ℕ => photonBallTail (Fintype.card M) L R) ∧
    (∀ (L : ℕ) (v : Space M), (∀ d : Occupation M, d.degree ≠ L → v d = 0) →
      ballEffect M R v = (photonBallTail (Fintype.card M) L R : ℂ) • v) ∧
    (∀ K : ℕ,
      sandwich (1 - photonCutoff M K) (ballEffect M R) ≤
        photonBallTail (Fintype.card M) (K + 1) R • (1 - photonCutoff M K)) := by
  intro M _ _ _ R hR
  have hm : 1 ≤ Fintype.card M := Fintype.card_pos_iff.mpr inferInstance
  exact ⟨integrableOn_opticalRankOne_ball hR.le, ballEffect_positive hR.le,
    ballEffect_le_one hR.le, fun L => photonBallTail_eq_integral hm L R,
    fun L => ⟨photonBallTail_nonneg _ L R, photonBallTail_le_one _ L R⟩,
    photonBallTail_antitone hm hR.le, fun L v hv => ballEffect_sector hR.le L v hv,
    fun K => ballEffect_high_energy K hR.le⟩

theorem weightedAcceptedTruncation :
∀ (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M],
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] [SeparableSpace E] [Nontrivial E],
  ∀ (K : ℕ) (R : ℝ), 0 < R →
  ∀ a : Amplitudes M → ℝ, Measurable a → AcceptanceBallBound M R a →
  ∀ (ρ : TC (EveSpace (Occupation M) E)) (hρ : ρ.val.IsPositive), (trace ρ).re ≤ 1 →
    let T := ofPositive ρ hρ
    let TK := photonTruncate K T
    Positive TK ∧ realTrace TK ≤ 1 ∧
    sandwich (evePhotonCutoff K) (operator TK) = operator TK ∧
    Integrable (weightedDensity M a T) volume ∧
    Integrable (weightedDensity M a TK) volume ∧
    (∀ α, Positive (weightedDensity M a T α) ∧ Positive (weightedDensity M a TK α)) ∧
    (∫ α, realTrace (weightedDensity M a T α)) ≤ 1 ∧
    (∫ α, realTrace (weightedDensity M a TK α)) ≤ 1 ∧
    Integrable (fun α => ‖weightedDensity M a T α - weightedDensity M a TK α‖) volume ∧
    (∫ α, ‖weightedDensity M a T α - weightedDensity M a TK α‖) ≤
      photonBallTail (Fintype.card M) (K + 1) R +
        2 * Real.sqrt (photonBallTail (Fintype.card M) (K + 1) R) := by
  intro M _ _ _ E _ _ _ _ _ K R hR a ha hb ρ hρ ht
  dsimp only
  have hT : Positive (ofPositive ρ hρ) := hρ
  have hp := photonTruncate_positive K hT
  have htK := (photonTruncate_trace_le K hT).trans ht
  have hiT := integrable_weightedDensity ha hb.unit (ofPositive ρ hρ)
  have hiK := integrable_weightedDensity ha hb.unit (photonTruncate K (ofPositive ρ hρ))
  exact ⟨hp, htK, photonTruncate_supported K _, hiT, hiK,
    fun α => ⟨weightedDensity_positive (fun β => (hb β).1) hT α,
      weightedDensity_positive (fun β => (hb β).1) hp α⟩,
    (integral_weightedDensity_trace_le ha hb.unit hT).trans ht,
    (integral_weightedDensity_trace_le ha hb.unit hp).trans htK,
    (hiT.sub hiK).norm, weightedTruncation_error K hR.le ha hb hT ht⟩

theorem recordedAcceptedTruncation :
∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] [SeparableSpace E] [Nontrivial E],
  ∀ n : ℕ, 1 ≤ n → ∀ (K : ℕ) (R : ℝ), 0 < R →
  ∀ A : Set (Records n), MeasurableSet A →
  (∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R) →
  ∀ (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive),
  (trace ρ).re ≤ 1 →
    let T := ofPositive ρ hρ
    let TK := photonTruncate K T
    Positive TK ∧ realTrace TK ≤ 1 ∧
    sandwich (evePhotonCutoff K) (operator TK) = operator TK ∧
    Integrable (fun z => ‖acceptedDensity n A T z - acceptedDensity n A TK z‖)
      (recordMeasure n) ∧
    (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A TK z‖ ∂recordMeasure n) ≤
      photonBallTail (2 * n) (K + 1) R +
        2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) := by
  intro E _ _ _ _ _ n hn K R hR A hA hB ρ hρ ht
  dsimp only
  have hT : Positive (ofPositive ρ hρ) := hρ
  exact ⟨photonTruncate_positive K hT, (photonTruncate_trace_le K hT).trans ht,
    photonTruncate_supported K _,
    ((integrable_acceptedDensity n hA _).sub (integrable_acceptedDensity n hA _)).norm,
    recordedTruncation_error n hn K hR.le hA hB hT ht⟩

end CVQKD.Energy

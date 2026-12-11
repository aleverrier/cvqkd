import CVQKD.HolevoScore.Geometry
import CVQKD.Parallel.Reconciliation.Protocol

/-! One-score acceptance predicate with the unchanged finite announcement,
code and deterministic decoder. The decoder cannot inspect the verification
seed. Native ready/transcript ordering, independent seed sampling, output
states and joint-key/abort security remain in the unfinished composition. -/
noncomputable section
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation

structure Protocol (n m r : ℕ) (q : Quantization) (F : Type*) [Fintype F] where
  divisible : 4 ∣ n
  n_pos : 0 < n
  verification_pos : 0 < r
  score : Score
  score_psd : score.psd
  score_nonzero : 0 < score.mA + score.mB
  A : ℝ
  B : ℝ
  tau : ℝ
  alice_upper_pos : 0 < A
  bob_upper_pos : 0 < B
  tau_pos : 0 < tau
  radiusMax_bound : Real.sqrt ((n : ℝ) * B) ≤ q.radiusMax
  H : Matrix (Fin m) (Fin (2*n)) (ZMod 2)
  decoder : Outcome n → Announcement n q → Syndrome m → Option (RawTargets n)
  decoder_measurable : ∀ c s, Measurable (fun X => decoder X c s)
  verification : F → RawTargets n → VerificationTag r
  seedProbability : F → ℝ
  seed_nonneg : ∀ f, 0 ≤ seedProbability f
  seed_sum : ∑ f, seedProbability f = 1
  twoUniversal : ∀ z z' : RawTargets n, z ≠ z' →
    (∑ f, if verification f z = verification f z' then seedProbability f else 0) ≤
      (2 : ℝ) ^ (-(r : ℤ))

namespace Protocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : Protocol n m r q F)

def syndrome (z : RawTargets n) : Syndrome m := binarySyndrome n m P.divisible P.H z

def guess (z : RawTargets n) (p : Outcome n × Outcome n) : Option (RawTargets n) :=
  P.decoder p.1 (announce n P.divisible q z p.2) (P.syndrome z)

/-- Decoder measurability on the actual full record follows from its fixed
measurable X dependence and the actual finite announcement map. -/
theorem measurable_guess (z : RawTargets n) : Measurable (P.guess z) := by
  have h : Measurable (fun p : Outcome n × Announcement n q =>
      P.decoder p.1 p.2 (P.syndrome z)) :=
    measurable_from_prod_countable_left (fun c => P.decoder_measurable c _)
  exact h.comp (measurable_fst.prodMk
    ((measurable_announce n P.divisible q z).comp measurable_snd))

/-- Alice's exact upper score from the existing finite reconstruction.
No upper reconstructed Bob-energy cap is imposed. -/
def upperScore (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : ℝ :=
  P.score.upper (‖X‖ ^ 2 / n) (bobUpper n q c / n)
    ((inner ℂ X (reconstruct n P.divisible q zhat c)).re / n)
    ((inner ℂ X (reconstruct n P.divisible q zhat c)).im / n)
    (‖X‖ * reconstructionBudget n q P.B / n)

/-- Alice's local energy and score predicate; `accepted` also requires a
matching verification tag. The predicate does not model message timing. -/
def certifiedAccept (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : Prop :=
  ‖X‖ ^ 2 / n ≤ P.A ∧ P.upperScore X c zhat ≤ P.tau

theorem continuous_upperScore (c : Announcement n q) (zhat : RawTargets n) :
    Continuous (fun X => P.upperScore X c zhat) := by
  unfold upperScore Score.upper
  fun_prop

theorem measurableSet_certifiedAccept (c : Announcement n q) (zhat : RawTargets n) :
    MeasurableSet {X | P.certifiedAccept X c zhat} := by
  change MeasurableSet ({X : Outcome n | ‖X‖ ^ 2 / n ≤ P.A} ∩
    {X | P.upperScore X c zhat ≤ P.tau})
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (P.continuous_upperScore c zhat).measurable measurable_const)

/-- Bob's inclusive continuous norm test. -/
def bobAccept (Y : Outcome n) : Prop := ‖Y‖ ^ 2 ≤ (n : ℝ) * P.B

theorem measurableSet_bobAccept : MeasurableSet {Y | P.bobAccept Y} :=
  measurableSet_le (measurable_norm.pow_const 2) measurable_const

/-- Acceptance requires a decoder guess, matching verification tag and Alice's
upper-score test. The decoder has no seed input; `none` never accepts. This
predicate alone does not prove a seed product law or ready-transcript order. -/
def accepted (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) : Prop :=
  P.bobAccept p.2 ∧ ∃ zhat, P.guess z p = some zhat ∧
    P.verification f zhat = P.verification f z ∧
    P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat

/-- The good branch is a mathematical restriction to the correct target;
there is no extra equality test performed by the parties. -/
def goodAccepted (z : RawTargets n) (p : Outcome n × Outcome n) : Prop :=
  P.bobAccept p.2 ∧ P.guess z p = some z ∧
    P.certifiedAccept p.1 (announce n P.divisible q z p.2) z

theorem goodAccepted_iff (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) :
    P.goodAccepted z p ↔ P.accepted z f p ∧ P.guess z p = some z := by
  constructor
  · rintro ⟨hB, hg, hc⟩
    exact ⟨⟨hB, z, hg, rfl, hc⟩, hg⟩
  · rintro ⟨⟨hB, zhat, hg, _hv, hc⟩, hz⟩
    have he : zhat = z := Option.some.inj (hg.symm.trans hz)
    subst zhat
    exact ⟨hB, hz, hc⟩

/-- With finite announcements, the X-dependent upper-score predicate remains
measurable on full continuous records. -/
theorem measurableSet_actualCertified (z zhat : RawTargets n) :
    MeasurableSet {p : Outcome n × Outcome n |
      P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat} := by
  have he : {p : Outcome n × Outcome n |
      P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat} =
      ⋃ c : Announcement n q,
        {p | announce n P.divisible q z p.2 = c} ∩
          {p | P.certifiedAccept p.1 c zhat} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨c, hc, h⟩
      simpa only [hc] using h
  rw [he]
  apply MeasurableSet.iUnion
  intro c
  exact ((measurableSet_singleton c).preimage
    ((measurable_announce n P.divisible q z).comp measurable_snd)).inter
      ((P.measurableSet_certifiedAccept c zhat).preimage measurable_fst)

theorem measurableSet_goodAccepted (z : RawTargets n) :
    MeasurableSet {p | P.goodAccepted z p} := by
  exact (P.measurableSet_bobAccept.preimage measurable_snd).inter
    (((measurableSet_singleton (some z)).preimage (P.measurable_guess z)).inter
      (P.measurableSet_actualCertified z z))

theorem measurableSet_accepted (z : RawTargets n) (f : F) :
    MeasurableSet {p | P.accepted z f p} := by
  apply (P.measurableSet_bobAccept.preimage measurable_snd).inter
  change MeasurableSet {p | ∃ zhat, _}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro zhat
  exact ((measurableSet_singleton (some zhat)).preimage (P.measurable_guess z)).inter
    ((MeasurableSet.const _).inter (P.measurableSet_actualCertified z zhat))

/-- Literal correct-target branch implies the one-score virtual event.
This applies the actual reconstruction theorem, not a supplied equivalence field. -/
theorem goodAccepted_implies_virtual (z : RawTargets n) (p : Outcome n × Outcome n)
    (h : P.goodAccepted z p) : p ∈ P.score.acceptance n P.A P.B P.tau := by
  have hI := bob_norm_interval n P.divisible q P.B P.radiusMax_bound z p.2 h.1
  have he := empiricalGram_mem_certifiedBox P.n_pos p.1 p.2
    (reconstruct n P.divisible q z (announce n P.divisible q z p.2)) hI.1 hI.2
    (reconstruction_error n P.divisible q P.B P.radiusMax_bound z p.2 h.1)
  have hs := P.score.le_upper_of_mem_certifiedBox P.score_psd.2.1 n p.1
    (reconstruct n P.divisible q z (announce n P.divisible q z p.2))
    (bobLower n q (announce n P.divisible q z p.2))
    (bobUpper n q (announce n P.divisible q z p.2)) (reconstructionBudget n q P.B) he
  have hnR : (0 : ℝ) < n := by exact_mod_cast P.n_pos
  refine ⟨h.2.2.1, (div_le_iff₀ hnR).mpr ?_, hs.trans h.2.2.2⟩
  simpa only [bobAccept, mul_comm] using h.1

/-- Requested event inclusion with verification and the actual correct guess. -/
theorem accepted_correct_implies_virtual (z : RawTargets n) (f : F)
    (p : Outcome n × Outcome n) (ha : P.accepted z f p)
    (hg : P.guess z p = some z) : p ∈ P.score.acceptance n P.A P.B P.tau :=
  P.goodAccepted_implies_virtual z p ((P.goodAccepted_iff z f p).mpr ⟨ha,hg⟩)

end Protocol
end CVQKD.HolevoScore

import CVQKD.Parallel.Reconciliation.Protocol
import CVQKD.VirtualSymmetry.Definitions

/-! Minimal deterministic statistical-test interface for the unchanged finite
message, verification, and hashing construction. The physical score adapter
proves every interface field from its literal acceptance rule. -/
noncomputable section
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation
namespace CVQKD.HolevoScore

structure StatisticalTest (n : ℕ) (hn : 4 ∣ n) (q : Quantization) where
  event : Set (Records n)
  measurable_event : MeasurableSet event
  invariant : AcceptanceInvariant n event
  radius : ℝ
  radius_pos : 0 < radius
  energy_bound : ∀ p ∈ event, ‖p.1‖^2+‖p.2‖^2 ≤ radius
  bobAccept : Outcome n → Prop
  measurable_bob : MeasurableSet {Y | bobAccept Y}
  aliceAccept : Outcome n → Announcement n q → RawTargets n → Prop
  measurable_alice : ∀ c z, MeasurableSet {X | aliceAccept X c z}
  correct_inclusion : ∀ z p, bobAccept p.2 →
    aliceAccept p.1 (announce n hn q z p.2) z → p ∈ event

/-- Fixed public protocol data. The two-universal collision condition is an
explicit property of the chosen verification family, not an output-state
hypothesis. Neither the code nor the verification length depends on the data. -/
structure KernelProtocol (n m r : ℕ) (q : Quantization) (F : Type*) [Fintype F] where
  divisible : 4 ∣ n
  n_pos : 0 < n
  verification_pos : 0 < r
  test : StatisticalTest n divisible q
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

namespace KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : KernelProtocol n m r q F)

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

/-- Alice's given finite-data test, evaluated only after verification. -/
def certifiedAccept (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : Prop :=
  P.test.aliceAccept X c zhat

theorem measurableSet_certifiedAccept (c : Announcement n q) (zhat : RawTargets n) :
    MeasurableSet {X | P.certifiedAccept X c zhat} := P.test.measurable_alice c zhat

def bobAccept (Y : Outcome n) : Prop := P.test.bobAccept Y

theorem measurableSet_bobAccept : MeasurableSet {Y | P.bobAccept Y} := P.test.measurable_bob

/-- Actual accepted branch: guess first, then independent seed and tag, then
Alice's supplied statistical test. `none` never accepts. -/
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

/-- With finite announcements, the X-dependent statistical predicate remains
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

/-- Correct reconciliation implies the supplied event by the deterministic
statistical test's proved inclusion. -/
theorem goodAccepted_implies_virtual (z : RawTargets n) (p : Records n)
    (h : P.goodAccepted z p) : p ∈ P.test.event :=
  P.test.correct_inclusion z p h.1 h.2.2

theorem four_le_n (P : KernelProtocol n m r q F) : 4 ≤ n := by
  have hd := Nat.mod_eq_zero_of_dvd P.divisible
  have hp := P.n_pos
  omega

/-- All data-dependent public messages, plus the independent public verification
seed. Ready and accept flags are fixed unit values on this accepted branch. -/
abbrev PublicTranscript (_P : KernelProtocol n m r q F) :=
  Announcement n q × F × Syndrome m × VerificationTag r × Unit × Unit

/-- A concrete pre-hashing output: Z remains private, whereas all public
announcements and the verification seed are explicitly retained. -/
def output (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) :
    RawTargets n × P.PublicTranscript :=
  (z, announce n P.divisible q z p.2, f, P.syndrome z, P.verification f z, (), ())

end KernelProtocol
end CVQKD.HolevoScore

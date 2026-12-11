import CVQKD.ThreeStatistic.Acceptance

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.ThreeStatistic
open CVQKD.Parallel.Reconciliation

structure Protocol3 (n m r : ℕ) (q : Quantization) (F : Type*) [Fintype F] where
  divisible : 4 ∣ n
  n_pos : 0 < n
  verification_pos : 0 < r
  rectangle : Rectangle3
  alice_upper_pos : 0 < rectangle.upper 0
  bob_upper_pos : 0 < rectangle.upper 1
  radiusMax_bound : Real.sqrt ((n : ℝ) * rectangle.upper 1) ≤ q.radiusMax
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

@[simp] theorem vec3_eta (v : Fin 3 → ℝ) : ![v 0, v 1, v 2] = v := by
  funext j
  fin_cases j <;> rfl

namespace Protocol3
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  (P : Protocol3 n m r q F)

/-- Finite bound over all announced symbols and guesses, including wrong guesses. -/
def reconstructionBound : ℝ :=
  ∑ z : RawTargets n, ∑ c : Announcement n q, ‖reconstruct n P.divisible q z c‖

def paddingScale : ℝ := (n : ℝ) * P.rectangle.upper 1 + 1 +
  P.reconstructionBound + reconstructionBudget n q (P.rectangle.upper 1)

def padding : ℝ := ((n : ℝ) * P.rectangle.upper 0 + 1) * P.paddingScale / n

theorem reconstructionBound_nonneg : 0 ≤ P.reconstructionBound := by
  unfold reconstructionBound
  positivity

theorem reconstruction_norm_le (z : RawTargets n) (c : Announcement n q) :
    ‖reconstruct n P.divisible q z c‖ ≤ P.reconstructionBound := by
  exact (Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (fun z _ => Finset.sum_nonneg (fun c _ => norm_nonneg _))
      (Finset.mem_univ z))

theorem paddingScale_nonneg : 0 ≤ P.paddingScale := by
  have := P.bob_upper_pos
  have := P.reconstructionBound_nonneg
  have := reconstructionBudget_nonneg n q (P.rectangle.upper 1)
  unfold paddingScale
  positivity

theorem padding_nonneg : 0 ≤ P.padding := by
  have := P.alice_upper_pos
  have := P.paddingScale_nonneg
  unfold padding
  positivity

/-- Compatibility transport of code, decoder, finite messages and public seeds.
The operational three-coordinate rule is certifiedAccept below. -/
def asLegacy : ReconciliationProtocol n m r q F where
  divisible := P.divisible
  n_pos := P.n_pos
  verification_pos := P.verification_pos
  rectangle := P.rectangle.padded P.padding P.padding_nonneg
  alice_upper_pos := P.alice_upper_pos
  bob_upper_pos := P.bob_upper_pos
  radiusMax_bound := P.radiusMax_bound
  H := P.H
  decoder := P.decoder
  decoder_measurable := P.decoder_measurable
  verification := P.verification
  seedProbability := P.seedProbability
  seed_nonneg := P.seed_nonneg
  seed_sum := P.seed_sum
  twoUniversal := P.twoUniversal

/-- Actual PE decision: exactly three coordinates, no imaginary-correlation test. -/
def certifiedAccept (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : Prop :=
  boxAccepted3 P.rectangle n X (reconstruct n P.divisible q zhat c)
    (bobLower n q c) (bobUpper n q c) (reconstructionBudget n q (P.rectangle.upper 1))

theorem measurableSet_certifiedAccept (c : Announcement n q) (zhat : RawTargets n) :
    MeasurableSet {X | P.certifiedAccept X c zhat} :=
  measurableSet_boxAccepted3 P.rectangle n _ _ _ _

/-- Exact adapter for every finite announcement and guess, including wrong ones. -/
theorem certifiedAccept_iff_legacy (X : Outcome n) (c : Announcement n q)
    (zhat : RawTargets n) : P.certifiedAccept X c zhat ↔ P.asLegacy.certifiedAccept X c zhat := by
  constructor
  · rintro ⟨hl, hu⟩
    have ha : ‖X‖ ^ 2 / n ≤ P.rectangle.upper 0 := hu 0
    have hs : ‖reconstruct n P.divisible q zhat c‖ +
        reconstructionBudget n q (P.rectangle.upper 1) ≤ P.paddingScale := by
      have := P.reconstruction_norm_le zhat c
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) P.bob_upper_pos.le
      unfold paddingScale
      linarith
    have hi := imaginary_box_bound P.n_pos X (reconstruct n P.divisible q zhat c) ha
      (reconstructionBudget_nonneg n q _) hs
    constructor <;> intro j <;> fin_cases j
    · exact hl 0
    · exact hl 1
    · exact hl 2
    · change -P.padding ≤ (inner ℂ X (reconstruct n P.divisible q zhat c)).im / n -
        ‖X‖ * reconstructionBudget n q (P.rectangle.upper 1) / n
      have := neg_abs_le ((inner ℂ X (reconstruct n P.divisible q zhat c)).im / (n : ℝ))
      change |_ / (n : ℝ)| + _ ≤ P.padding at hi
      linarith
    · exact hu 0
    · exact hu 1
    · exact hu 2
    · change (inner ℂ X (reconstruct n P.divisible q zhat c)).im / n +
        ‖X‖ * reconstructionBudget n q (P.rectangle.upper 1) / n ≤ P.padding
      change |_ / (n : ℝ)| + _ ≤ P.padding at hi
      linarith [le_abs_self ((inner ℂ X (reconstruct n P.divisible q zhat c)).im / (n : ℝ))]
  · intro h
    exact ⟨by simpa [asLegacy, Rectangle3.padded, measured] using measured_mono h.1,
      by simpa [asLegacy, Rectangle3.padded, measured] using measured_mono h.2⟩

/-- Decoder guess precedes the independent verification seed, as in the old protocol. -/
def accepted (z : RawTargets n) (f : F) (p : Records n) : Prop :=
  P.asLegacy.bobAccept p.2 ∧ ∃ zhat, P.asLegacy.guess z p = some zhat ∧
    P.verification f zhat = P.verification f z ∧
    P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat

theorem accepted_iff_legacy (z : RawTargets n) (f : F) (p : Records n) :
    P.accepted z f p ↔ P.asLegacy.accepted z f p := by
  simp only [accepted, ReconciliationProtocol.accepted, certifiedAccept_iff_legacy]
  rfl

theorem goodAccepted_implies_virtual3 (z : RawTargets n) (p : Records n)
    (h : P.asLegacy.goodAccepted z p) : p ∈ gramAcceptance3 n P.rectangle.lower P.rectangle.upper := by
  have hv := P.asLegacy.goodAccepted_implies_virtual z p h
  rw [gramAcceptance3, Set.mem_preimage, empiricalGram3_agreement]
  exact ⟨by simpa [asLegacy, Rectangle3.padded, measured] using measured_mono hv.1,
    by simpa [asLegacy, Rectangle3.padded, measured] using measured_mono hv.2⟩

theorem legacy_virtual_eq :
    virtualGramEvent n P.asLegacy.rectangle.region = gramAcceptance3 n P.rectangle.lower P.rectangle.upper := by
  ext p
  rw [gramAcceptance3, Set.mem_preimage, empiricalGram3_agreement]
  constructor
  · intro h
    exact ⟨by simpa [asLegacy, Rectangle3.padded, measured] using measured_mono h.1,
      by simpa [asLegacy, Rectangle3.padded, measured] using measured_mono h.2⟩
  · intro h
    have ha : ‖p.1‖ ^ 2 / n ≤ P.rectangle.upper 0 := h.2 0
    have hb : ‖p.2‖ ^ 2 / n ≤ P.rectangle.upper 1 := h.2 1
    have hs : ‖p.2‖ + 0 ≤ P.paddingScale := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast P.n_pos
      have hbn := (div_le_iff₀ hnR).mp hb
      have hnorm : ‖p.2‖ ≤ (n : ℝ) * P.rectangle.upper 1 + 1 := by
        nlinarith [sq_nonneg (‖p.2‖ - 1)]
      have := P.reconstructionBound_nonneg
      have := reconstructionBudget_nonneg n q (P.rectangle.upper 1)
      unfold paddingScale
      linarith
    have hi := imaginary_box_bound P.n_pos p.1 p.2 ha (le_refl 0) hs
    simp only [mul_zero, zero_div, add_zero] at hi
    change |(inner ℂ p.1 p.2).im / (n : ℝ)| ≤ P.padding at hi
    constructor <;> intro j <;> fin_cases j
    · exact h.1 0
    · exact h.1 1
    · exact h.1 2
    · exact (abs_le.mp hi).1
    · exact h.2 0
    · exact h.2 1
    · exact h.2 2
    · exact (abs_le.mp hi).2

end Protocol3
end CVQKD.ThreeStatistic

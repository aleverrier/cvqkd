import CVQKD.HolevoScore.Protocol

/-! Exact allowance for the literal finite quantizer. The two correlation
coordinates each contribute the whole-interval factor two. Both energy caps
refer to the true records; there is no reconstructed Bob-energy cap. -/
noncomputable section
open scoped BigOperators Matrix
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation

/-- The sharp normalized radial-endpoint allowance for n/4 blocks. -/
def radialEnergyAllowance (q : Quantization) (B : ℝ) : ℝ :=
  q.deltaR * Real.sqrt B + q.deltaR ^ 2 / 4

/-- The normalized correlation radius under the actual Alice and Bob caps. -/
def correlationAllowance (q : Quantization) (A B : ℝ) : ℝ :=
  Real.sqrt A * (q.deltaR / 2 + Real.sqrt (8 * B) / q.J)

/-- Fixed reconstruction allowance, including both whole-interval factors. -/
def Score.reconstructionAllowance (M : Score) (q : Quantization) (A B : ℝ) : ℝ :=
  M.mB * radialEnergyAllowance q B +
    2 * (|M.qR| + |M.qI|) * correlationAllowance q A B

theorem block_count_cast {n : ℕ} (hn : 4 ∣ n) :
    ((n / 4 : ℕ) : ℝ) = (n : ℝ) / 4 := by
  have h : ((n / 4 : ℕ) : ℝ) * 4 = (n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hn
  linarith

theorem sqrt_block_count {n : ℕ} (hn : 4 ∣ n) :
    Real.sqrt (n / 4 : ℕ) = Real.sqrt (n : ℝ) / 2 := by
  rw [block_count_cast hn, Real.sqrt_div (Nat.cast_nonneg n)]
  norm_num

theorem sum_block_radii_le (n : ℕ) (hn : 4 ∣ n) (Y : Outcome n) :
    (∑ b : Fin (n / 4), ‖blockCoordinates n hn Y b‖) ≤
      Real.sqrt (n / 4 : ℕ) * ‖Y‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (n / 4)))
    (fun _ => (1 : ℝ)) (fun b => ‖blockCoordinates n hn Y b‖)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_block_norm_sq,
    Real.sqrt_sq (norm_nonneg Y)] using h

/-- Upper radial endpoint excess on the actual record, before normalization. -/
theorem bobUpper_gap_raw (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (z : RawTargets n) (Y : Outcome n) :
    bobUpper n q (announce n hn q z Y) - ‖Y‖ ^ 2 ≤
      2 * Real.sqrt (n / 4 : ℕ) * q.deltaR * ‖Y‖ +
        (n / 4 : ℕ) * q.deltaR ^ 2 := by
  have hb : ∀ b : Fin (n / 4),
      (q.radial ‖blockCoordinates n hn Y b‖ + q.deltaR) ^ 2 ≤
        ‖blockCoordinates n hn Y b‖ ^ 2 +
          2 * q.deltaR * ‖blockCoordinates n hn Y b‖ + q.deltaR ^ 2 := by
    intro b
    have hr := q.radial_nonneg (norm_nonneg (blockCoordinates n hn Y b))
    have hl := q.radial_le ‖blockCoordinates n hn Y b‖
    nlinarith [q.deltaR_pos, norm_nonneg (blockCoordinates n hn Y b)]
  have h := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin (n/4)))) => hb b)
  change bobUpper n q (announce n hn q z Y) ≤ _ at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_block_norm_sq] at h
  have hs := mul_le_mul_of_nonneg_left (sum_block_radii_le n hn Y)
    (show 0 ≤ 2 * q.deltaR by linarith [q.deltaR_pos])
  nlinarith

theorem normalized_radial_allowance {n : ℕ} (hn0 : 0 < n) (hn : 4 ∣ n)
    (q : Quantization) (B : ℝ) :
    (2 * Real.sqrt (n / 4 : ℕ) * q.deltaR * Real.sqrt ((n : ℝ)*B) +
      (n / 4 : ℕ) * q.deltaR ^ 2) / n = radialEnergyAllowance q B := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
  rw [sqrt_block_count hn, block_count_cast hn,
    Real.sqrt_mul (Nat.cast_nonneg n)]
  dsimp [radialEnergyAllowance]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- Exact Bob endpoint allowance from the actual floor announcements and cap. -/
theorem bobUpper_gap {n : ℕ} (hn0 : 0 < n) (hn : 4 ∣ n) (q : Quantization)
    (B : ℝ) (hmax : Real.sqrt ((n : ℝ)*B) ≤ q.radiusMax)
    (z : RawTargets n) (Y : Outcome n) (hBob : ‖Y‖^2 ≤ (n : ℝ)*B) :
    0 ≤ bobUpper n q (announce n hn q z Y)/n - ‖Y‖^2/n ∧
    bobUpper n q (announce n hn q z Y)/n - ‖Y‖^2/n ≤ radialEnergyAllowance q B := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hI := (bob_norm_interval n hn q B hmax z Y hBob).2
  have hY : ‖Y‖ ≤ Real.sqrt ((n : ℝ)*B) := by
    rw [Real.le_sqrt (norm_nonneg Y) (by nlinarith [sq_nonneg ‖Y‖])]
    exact hBob
  have hraw := bobUpper_gap_raw n hn q z Y
  have hmul := mul_le_mul_of_nonneg_left hY
    (show 0 ≤ 2 * Real.sqrt (n / 4 : ℕ) * q.deltaR from
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) q.deltaR_pos.le)
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hI hnR.le)
  · rw [← sub_div, ← normalized_radial_allowance hn0 hn q B]
    exact div_le_div_of_nonneg_right (by linarith) hnR.le

theorem reconstructionBudget_factor {n : ℕ} (hn : 4 ∣ n)
    (q : Quantization) (B : ℝ) :
    reconstructionBudget n q B = Real.sqrt (n : ℝ) *
      (q.deltaR / 2 + Real.sqrt (8 * B) / q.J) := by
  rw [reconstructionBudget, sqrt_block_count hn,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  dsimp [Quantization.deltaAlpha]
  ring

/-- The actual correlation radius is bounded by the fixed allowance on Alice's
true energy cap, with no stochastic assumption about quantization. -/
theorem normalized_correlation_allowance {n : ℕ} (hn0 : 0 < n) (hn : 4 ∣ n)
    (q : Quantization) (A B : ℝ) (X : Outcome n) (hAlice : ‖X‖^2/n ≤ A) :
    ‖X‖ * reconstructionBudget n q B / n ≤ correlationAllowance q A B := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hXsq : ‖X‖^2 ≤ (n : ℝ)*A := by
    simpa only [mul_comm] using (div_le_iff₀ hnR).mp hAlice
  have hX : ‖X‖ ≤ Real.sqrt ((n : ℝ)*A) := by
    rw [Real.le_sqrt (norm_nonneg X) (by nlinarith [sq_nonneg ‖X‖])]
    exact hXsq
  calc
    _ ≤ Real.sqrt ((n : ℝ)*A) * reconstructionBudget n q B / n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hX (reconstructionBudget_nonneg n q B)) hnR.le
    _ = correlationAllowance q A B := by
      rw [reconstructionBudget_factor hn, Real.sqrt_mul (Nat.cast_nonneg n)]
      dsimp [correlationAllowance]
      calc
        _ = (Real.sqrt (n : ℝ)^2 / n) *
            (Real.sqrt A * (q.deltaR / 2 + Real.sqrt (8*B) / q.J)) := by ring
        _ = _ := by rw [Real.sq_sqrt hnR.le, div_self hnR.ne', one_mul]

namespace Protocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : Protocol n m r q F)

/-- Full quantizer-specific one-score gap, for the literal correct target and
both true energy caps. It contains both real and imaginary errors and factor 2. -/
theorem upperScore_gap (z : RawTargets n) (X Y : Outcome n)
    (hAlice : ‖X‖^2/n ≤ P.A) (hBob : P.bobAccept Y) :
    0 ≤ P.upperScore X (announce n P.divisible q z Y) z -
      P.score.value (empiricalGram n X Y) ∧
    P.upperScore X (announce n P.divisible q z Y) z -
      P.score.value (empiricalGram n X Y) ≤
        P.score.reconstructionAllowance q P.A P.B := by
  have hI := bob_norm_interval n P.divisible q P.B P.radiusMax_bound z Y hBob
  have he := empiricalGram_mem_certifiedBox P.n_pos X Y
    (reconstruct n P.divisible q z (announce n P.divisible q z Y)) hI.1 hI.2
    (reconstruction_error n P.divisible q P.B P.radiusMax_bound z Y hBob)
  dsimp [certifiedBox, empiricalGram] at he
  have hr : |(inner ℂ X (reconstruct n P.divisible q z (announce n P.divisible q z Y))).re/n -
      (inner ℂ X Y).re/n| ≤ ‖X‖ * reconstructionBudget n q P.B/n :=
    abs_le.mpr ⟨by linarith [he.2.2.2.2.1], by linarith [he.2.2.2.1]⟩
  have hi : |(inner ℂ X (reconstruct n P.divisible q z (announce n P.divisible q z Y))).im/n -
      (inner ℂ X Y).im/n| ≤ ‖X‖ * reconstructionBudget n q P.B/n :=
    abs_le.mpr ⟨by linarith [he.2.2.2.2.2.2], by linarith [he.2.2.2.2.2.1]⟩
  have hb := bobUpper_gap P.n_pos P.divisible q P.B P.radiusMax_bound z Y hBob
  have hgap := P.score.upper_gap P.score_psd.2.1 (‖X‖^2/n) (‖Y‖^2/n)
    ((inner ℂ X Y).re/n) ((inner ℂ X Y).im/n)
    (bobUpper n q (announce n P.divisible q z Y)/n)
    ((inner ℂ X (reconstruct n P.divisible q z (announce n P.divisible q z Y))).re/n)
    ((inner ℂ X (reconstruct n P.divisible q z (announce n P.divisible q z Y))).im/n)
    (‖X‖ * reconstructionBudget n q P.B/n) (radialEnergyAllowance q P.B)
    hb.1 hb.2 hr hi
  refine ⟨hgap.1, hgap.2.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left
    (normalized_correlation_allowance P.n_pos P.divisible q P.A P.B X hAlice)
    (by positivity : 0 ≤ 2 * (|P.score.qR| + |P.score.qI|))
  dsimp [Score.reconstructionAllowance]
  linarith

/-- Explicit correct-guess form; correctness is a proof premise, not a new test. -/
theorem upperScore_gap_of_correct_guess (z zhat : RawTargets n) (p : Outcome n × Outcome n)
    (hguess : P.guess z p = some zhat) (hcorrect : P.guess z p = some z)
    (hAlice : ‖p.1‖^2/n ≤ P.A) (hBob : P.bobAccept p.2) :
    0 ≤ P.upperScore p.1 (announce n P.divisible q z p.2) zhat -
      P.score.value (empiricalGram n p.1 p.2) ∧
    P.upperScore p.1 (announce n P.divisible q z p.2) zhat -
      P.score.value (empiricalGram n p.1 p.2) ≤
        P.score.reconstructionAllowance q P.A P.B := by
  have he : zhat = z := Option.some.inj (hguess.symm.trans hcorrect)
  subst zhat
  exact P.upperScore_gap z p.1 p.2 hAlice hBob

end Protocol
end CVQKD.HolevoScore

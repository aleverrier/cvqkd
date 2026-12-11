import CVQKD.HolevoScore.Normalized
import CVQKD.HolevoScore.Kernel.Adapter

/-! Exact protocol transfer from weighted scores to the v0.35 convention.
All real quotients are exact. The decoder, finite messages, randomness, and
energy tests are preserved. Equality of the kernel protocol below identifies
the complete batched outputs, not just their acceptance probabilities. -/
noncomputable section
open scoped BigOperators Classical
open MeasureTheory
namespace CVQKD.HolevoScore.Protocol
open CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  (P : Protocol n m r q V)

def rescale (k : ℝ) (hk : 0 < k) : Protocol n m r q V :=
  { P with
    score := P.score.rescale k
    score_psd := P.score.rescale_psd P.score_psd hk
    score_nonzero := by
      change 0 < P.score.mA / k + P.score.mB / k
      rw [← add_div]
      exact div_pos P.score_nonzero hk
    tau := P.tau / k
    tau_pos := div_pos P.tau_pos hk }

theorem rescale_upperScore (k : ℝ) (hk : 0 < k)
    (X : Outcome n) (c : Announcement n q) (z : RawTargets n) :
    (P.rescale k hk).upperScore X c z = P.upperScore X c z / k := by
  exact P.score.rescale_upper hk _ _ _ _ _

theorem rescale_certifiedAccept (k : ℝ) (hk : 0 < k)
    (X : Outcome n) (c : Announcement n q) (z : RawTargets n) :
    (P.rescale k hk).certifiedAccept X c z ↔ P.certifiedAccept X c z := by
  change (‖X‖ ^ 2 / n ≤ P.A ∧ (P.rescale k hk).upperScore X c z ≤ P.tau / k) ↔
    (‖X‖ ^ 2 / n ≤ P.A ∧ P.upperScore X c z ≤ P.tau)
  rw [rescale_upperScore, div_le_div_iff_of_pos_right hk]

theorem rescale_accepted (k : ℝ) (hk : 0 < k)
    (z : RawTargets n) (v : V) (xy : Records n) :
    (P.rescale k hk).accepted z v xy ↔ P.accepted z v xy := by
  simp only [accepted, rescale_certifiedAccept]
  rfl

theorem rescale_statisticalTest (k : ℝ) (hk : 0 < k) :
    (P.rescale k hk).statisticalTest = P.statisticalTest := by
  have he := P.score.rescale_acceptance hk n P.A P.B P.tau
  have ha : (P.rescale k hk).certifiedAccept = P.certifiedAccept := by
    funext X c z
    exact propext (P.rescale_certifiedAccept k hk X c z)
  unfold statisticalTest
  simp only [rescale] at he ha ⊢
  congr 1

/-- Equality includes the actual decision functions and their measurable
events, so every batched output construction transports without approximation. -/
theorem rescale_toKernel (k : ℝ) (hk : 0 < k) :
    (P.rescale k hk).toKernel = P.toKernel := by
  unfold toKernel
  rw [rescale_statisticalTest]
  rfl

end CVQKD.HolevoScore.Protocol

namespace CVQKD.V035
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation

/-- A protocol whose test matrix has Bob diagonal exactly one. The Holevo
multiplier belongs to the analytic witness, not to this test matrix. -/
structure Protocol (n m r : ℕ) (q : Quantization) (V : Type*) [Fintype V] where
  data : HolevoScore.Protocol n m r q V
  bob_eq_one : data.score.mB = 1

namespace Protocol
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]

theorem score_eq_residual (P : Protocol n m r q V) :
    P.data.score = residualScore P.data.score.prediction P.data.score.penalty := by
  have hB : 0 < P.data.score.mB := by rw [P.bob_eq_one]; norm_num
  have he : P.data.score.normalized = P.data.score := by
    cases hM : P.data.score with
    | mk a b r i =>
      have hb : b = 1 := by simpa only [hM] using P.bob_eq_one
      simp [Score.normalized, Score.rescale, hb]
  exact he.symm.trans (P.data.score.normalized_eq_residual hB)

theorem penalty_nonneg (P : Protocol n m r q V) : 0 ≤ P.data.score.penalty :=
  P.data.score.penalty_nonneg P.data.score_psd (by rw [P.bob_eq_one]; norm_num)

/-- The protocol's implemented score is the manuscript's norm expression,
on the same complex-valued continuous records and with no additional scaling. -/
theorem score_statistic (P : Protocol n m r q V)
    (X Y : CVQKD.VirtualSymmetry.Outcome n) :
    P.data.score.value (CVQKD.Parallel.Reconciliation.empiricalGram n X Y) =
      residualStatistic n P.data.score.prediction P.data.score.penalty X Y := by
  conv_lhs => rw [P.score_eq_residual]
  exact residualScore_empirical n _ _ X Y

/-- Convert any positive-Bob weighted protocol without a rounding step. -/
def ofWeighted (P : HolevoScore.Protocol n m r q V) (hB : 0 < P.score.mB) :
    Protocol n m r q V where
  data := P.rescale P.score.mB hB
  bob_eq_one := P.score.normalized_bob hB

theorem ofWeighted_toKernel (P : HolevoScore.Protocol n m r q V)
    (hB : 0 < P.score.mB) : (ofWeighted P hB).data.toKernel = P.toKernel :=
  P.rescale_toKernel P.score.mB hB

end Protocol
end CVQKD.V035

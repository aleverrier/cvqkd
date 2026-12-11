import CVQKD.Parallel.Reconciliation.Protocol
import CVQKD.VirtualSymmetry.Definitions

/-! Exact geometry needed to feed the existing arbitraryInputReduction.
These are deterministic properties of the same fixed acceptance rectangle,
without an analytic component certificate or security assumption. -/
noncomputable section
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation
namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  (P : ReconciliationProtocol n m r q F)

theorem four_le_n (P : ReconciliationProtocol n m r q F) : 4 ≤ n := by
  have hd := Nat.mod_eq_zero_of_dvd P.divisible
  have hp := P.n_pos
  omega

/-- This is exactly the radius R=n(A_++B_+) of the existing reduction. -/
def energyRadius : ℝ := (n : ℝ) * (P.rectangle.upper 0 + P.rectangle.upper 1)

theorem energyRadius_pos : 0 < P.energyRadius := by
  unfold energyRadius
  exact mul_pos (by exact_mod_cast P.n_pos) (add_pos P.alice_upper_pos P.bob_upper_pos)

/-- The actual virtual event has the invariance type used by the prior theorem. -/
theorem virtual_event_invariant :
    AcceptanceInvariant n (virtualGramEvent n P.rectangle.region) := by
  intro U p
  exact virtualGramEvent_invariant n P.rectangle.region U p.1 p.2

/-- Same inclusive upper norm bounds and the same continuous records. -/
theorem virtual_event_energy_bound (p : Records n)
    (hp : p ∈ virtualGramEvent n P.rectangle.region) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ P.energyRadius := by
  have hn : (0 : ℝ) < n := by exact_mod_cast P.n_pos
  have hA : ‖p.1‖ ^ 2 / n ≤ P.rectangle.upper 0 := hp.2 0
  have hB : ‖p.2‖ ^ 2 / n ≤ P.rectangle.upper 1 := hp.2 1
  have ha := (div_le_iff₀ hn).mp hA
  have hb := (div_le_iff₀ hn).mp hB
  dsimp [energyRadius]
  nlinarith

end ReconciliationProtocol
end CVQKD.Parallel.Reconciliation

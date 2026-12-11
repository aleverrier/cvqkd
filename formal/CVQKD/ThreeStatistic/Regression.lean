import CVQKD.ThreeStatistic.Application

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.ThreeStatistic.Regression
open CVQKD.Parallel.Reconciliation

/-- The operational reconstructed-box decision depends on energies and real
correlation only, for fixed finite Bob endpoints and reconstruction budget. -/
theorem box_test_ignores_imaginary (E : Rectangle3) (n : ℕ)
    (X Yhat X' Yhat' : Outcome n) (bLo bHi D : ℝ)
    (hX : ‖X‖ = ‖X'‖) (hR : (inner ℂ X Yhat).re = (inner ℂ X' Yhat').re) :
    boxAccepted3 E n X Yhat bLo bHi D ↔ boxAccepted3 E n X' Yhat' bLo bHi D := by
  simp [boxAccepted3, measured, boxLower, boxUpper, hX, hR]

def probeRectangle : Rectangle3 where
  lower := fun _ => -1
  upper := fun _ => 1
  consistent := fun _ => by norm_num

def probeQuantizer : Quantization where
  deltaR := 1
  deltaR_pos := by norm_num
  radialLevels := 4
  J := 1
  J_pos := by norm_num

def probeProtocol : Protocol3 4 0 8 probeQuantizer Unit where
  divisible := by decide
  n_pos := by decide
  verification_pos := by decide
  rectangle := probeRectangle
  alice_upper_pos := by norm_num [probeRectangle]
  bob_upper_pos := by norm_num [probeRectangle]
  radiusMax_bound := by norm_num [probeRectangle, probeQuantizer, Quantization.radiusMax]
  H := 0
  decoder := fun _ _ _ => some (fun _ _ => false)
  decoder_measurable := fun _ _ => measurable_const
  verification := fun _ z => rawTargetEquiv 4 (by decide) z
  seedProbability := fun _ => 1
  seed_nonneg := fun _ => by norm_num
  seed_sum := by simp
  twoUniversal := by
    intro z z' hne
    have h : rawTargetEquiv 4 (by decide) z ≠ rawTargetEquiv 4 (by decide) z' :=
      fun he => hne ((rawTargetEquiv 4 (by decide)).injective he)
    simp only [h, ↓reduceIte, Finset.sum_const_zero]
    positivity

/-- Concrete operational witness: the changed protocol is not identically aborting.
A single record is not a positive probability or an honest-yield claim. -/
theorem probe_accepts :
    probeProtocol.accepted (fun _ _ => false) () (0,0) := by
  refine ⟨?_, (fun _ _ => false), rfl, rfl, ?_⟩
  · change ‖(0 : Outcome 4)‖ ^ 2 ≤ (4 : ℝ) * 1
    norm_num
  · change boxAccepted3 probeRectangle 4 0 _ _ _ _
    have hr : ∀ b : Fin (4 / 4), announcedRadius probeQuantizer
        (announce 4 (by decide) probeQuantizer (fun _ _ => false) 0 b) = 0 := by
      intro b
      simp [announce, Quantization.radial_zero]
    simp only [boxAccepted3, measured, boxLower, boxUpper, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, inner_zero_left, zero_mul, sub_zero, add_zero]
    constructor <;> intro j <;> fin_cases j <;>
      norm_num [probeRectangle, bobLower, bobUpper, hr, probeQuantizer, Matrix.cons_val_two]

end CVQKD.ThreeStatistic.Regression

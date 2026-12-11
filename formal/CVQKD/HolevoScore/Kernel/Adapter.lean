import CVQKD.HolevoScore.Protocol
import CVQKD.HolevoScore.Kernel.Base

/-! The literal score protocol instantiates the generic finite-kernel interface.
Every event, energy, measurability and correct-target inclusion field is proved.
Acceptance and the decoder agree definitionally on every record and guess. -/
noncomputable section
open MeasureTheory CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation
namespace CVQKD.HolevoScore.Protocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  (P : Protocol n m r q F)

theorem tests_imply_virtual (z : RawTargets n) (p : Records n)
    (hB : P.bobAccept p.2)
    (hAlice : P.certifiedAccept p.1 (announce n P.divisible q z p.2) z) :
    p ∈ P.score.acceptance n P.A P.B P.tau := by
  have hI := bob_norm_interval n P.divisible q P.B P.radiusMax_bound z p.2 hB
  have he := empiricalGram_mem_certifiedBox P.n_pos p.1 p.2
    (reconstruct n P.divisible q z (announce n P.divisible q z p.2)) hI.1 hI.2
    (reconstruction_error n P.divisible q P.B P.radiusMax_bound z p.2 hB)
  have hs := P.score.le_upper_of_mem_certifiedBox P.score_psd.2.1 n p.1
    (reconstruct n P.divisible q z (announce n P.divisible q z p.2))
    (bobLower n q (announce n P.divisible q z p.2))
    (bobUpper n q (announce n P.divisible q z p.2)) (reconstructionBudget n q P.B) he
  have hnR : (0 : ℝ) < n := by exact_mod_cast P.n_pos
  refine ⟨hAlice.1, (div_le_iff₀ hnR).mpr ?_, hs.trans hAlice.2⟩
  simpa only [bobAccept, mul_comm] using hB

def statisticalTest : StatisticalTest n P.divisible q where
  event := P.score.acceptance n P.A P.B P.tau
  measurable_event := P.score.measurableSet_acceptance n P.A P.B P.tau
  invariant := fun U z => P.score.acceptance_invariant n P.A P.B P.tau U z.1 z.2
  radius := (n : ℝ)*(P.A+P.B)
  radius_pos := mul_pos (Nat.cast_pos.mpr P.n_pos) (add_pos P.alice_upper_pos P.bob_upper_pos)
  energy_bound := fun _ h => P.score.acceptance_energy P.n_pos P.A P.B P.tau h
  bobAccept := P.bobAccept
  measurable_bob := P.measurableSet_bobAccept
  aliceAccept := P.certifiedAccept
  measurable_alice := P.measurableSet_certifiedAccept
  correct_inclusion := P.tests_imply_virtual

def toKernel : KernelProtocol n m r q F where
  divisible := P.divisible
  n_pos := P.n_pos
  verification_pos := P.verification_pos
  test := P.statisticalTest
  H := P.H
  decoder := P.decoder
  decoder_measurable := P.decoder_measurable
  verification := P.verification
  seedProbability := P.seedProbability
  seed_nonneg := P.seed_nonneg
  seed_sum := P.seed_sum
  twoUniversal := P.twoUniversal

@[simp] theorem toKernel_guess (z : RawTargets n) (p : Records n) :
    P.toKernel.guess z p = P.guess z p := rfl

@[simp] theorem toKernel_accepted (z : RawTargets n) (f : F) (p : Records n) :
    P.toKernel.accepted z f p ↔ P.accepted z f p := Iff.rfl

@[simp] theorem toKernel_goodAccepted (z : RawTargets n) (p : Records n) :
    P.toKernel.goodAccepted z p ↔ P.goodAccepted z p := Iff.rfl

@[simp] theorem toKernel_test : P.toKernel.test = P.statisticalTest := rfl

end CVQKD.HolevoScore.Protocol

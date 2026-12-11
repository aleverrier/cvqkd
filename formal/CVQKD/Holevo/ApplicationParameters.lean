import CVQKD.Holevo.Refined.Endpoint405
import CVQKD.Benchmark.Parameters

/-! The literal moderate-loss anchor. The original confidence rectangle has
strictly positive widths; only analysis parameters are selected here. -/
noncomputable section
namespace CVQKD.HolevoApplication
open JointHolevoPilot CVQKD.Parallel.Reconciliation

def cutoff : ℕ := 200000000
def eta : ℝ := 7 / 9
def thermalT : ℝ := 127
def verificationLength : ℕ := 40
def epsilonPA : ℝ := 1 / 2 ^ 40
def chiBar : ℝ := 81 / 200
def leakageKeyBudget : ℕ := 158848800
/-- Fixed integer motivated by a separate dimension-eight net-beta=0.90 model.
No information or decoder-performance assertion is used in the security proof. -/
def syndromeLength : ℕ := 140025480
def keyLength : ℕ := 18823320

theorem example_budget : syndromeLength + keyLength = leakageKeyBudget := by
  norm_num [syndromeLength, keyLength, leakageKeyBudget]

def source : CVQKD.Parallel.SourceReplacement.Parameter where
  val := Real.sqrt (1 / 2)
  pos := Real.sqrt_pos.mpr (by norm_num)
  lt_one := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

/-- One explicit existing finite quantizer; its geometric range is checked below. -/
def quantization : Quantization := CVQKD.Benchmark.quantization

theorem source_square : source.val ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
theorem source_modulation : 2 * source.val ^ 2 / (1 - source.val ^ 2) = 2 := by
  rw [source_square]
  norm_num

theorem source_alice_variance : 1 / (1 - source.val ^ 2) = centre 0 := by
  rw [source_square]
  norm_num [centre]

theorem modes_ge_four : 4 ≤ modes := by norm_num [modes]
theorem modes_pos : 0 < modes := by norm_num [modes]
theorem modes_divisible : 4 ∣ modes := by norm_num [modes]
theorem eta_pos : 0 < eta := by norm_num [eta]
theorem eta_lt_one : eta < 1 := by norm_num [eta]
theorem thermalT_pos : 0 < thermalT := by norm_num [thermalT]
theorem epsilonPA_pos : 0 < epsilonPA := by norm_num [epsilonPA]
theorem verificationLength_pos : 0 < verificationLength := by norm_num [verificationLength]

theorem halfWidth_pos (j : Fin 4) : 0 < halfWidth j := by
  have ht := transmission_pos
  fin_cases j <;> dsimp [halfWidth, centre, modes] <;> positivity

theorem rectangle_width_pos (j : Fin 4) : rectangle.lower j < rectangle.upper j := by
  dsimp [rectangle, exactLower, exactUpper]
  linarith [halfWidth_pos j]

theorem alice_upper_pos : 0 < rectangle.upper 0 := by
  change 0 < centre 0 + halfWidth 0
  have hc : centre 0 = 2 := rfl
  rw [hc]
  linarith [halfWidth_pos 0]

theorem bob_upper_pos : 0 < rectangle.upper 1 := by
  change 0 < centre 1 + halfWidth 1
  linarith [centre_b_bounds.1, halfWidth_pos 1]

theorem upper_bounds (j : Fin 4) : rectangle.upper j ≤ rationalUpper j := by
  have hr := exact_rectangle_enclosed (show exactUpper ∈ Set.Icc exactLower exactUpper from
    ⟨rectangle.consistent, le_rfl⟩)
  exact hr.2 j

theorem radiusMax_bound : Real.sqrt ((modes : ℝ) * rectangle.upper 1) ≤
    quantization.radiusMax := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num [quantization, CVQKD.Benchmark.quantization, Quantization.radiusMax]
  · have hb := upper_bounds 1
    norm_num [modes, quantization, CVQKD.Benchmark.quantization, Quantization.radiusMax,
      rationalUpper] at hb ⊢
    linarith

end CVQKD.HolevoApplication

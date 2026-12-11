import CVQKD.Parallel.Probability.Confidence
import CVQKD.Parallel.Reconciliation.AcceptanceBox
import CVQKD.Parallel.Reconciliation.Quantization
import CVQKD.Parallel.SourceReplacement.Vector

/-! One fixed 100-million-signal identity-channel security design.
The scalar definitions are not an assertion of security or honest acceptance.
The rectangle has positive widths; its definition is shared by the confidence
certificate and the eventual literal protocol record. -/
noncomputable section
namespace CVQKD.Benchmark
open CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation

def modes : ℕ := 100000000
def cutoff : ℕ := 16 * modes
def eta : ℝ := 63 / 64
def thermalT : ℝ := 512
def confidenceU : ℝ := 256
def chiBar : ℝ := 3 / 4
def syndromeBudget : ℕ := modes
def verificationLength : ℕ := 40
def keyLength : ℕ := 20000000
def epsilonPA : ℝ := 1 / 2 ^ 40

def source : CVQKD.Parallel.SourceReplacement.Parameter where
  val := 7 / 9
  pos := by norm_num
  lt_one := by norm_num

def variance : ℝ := 81 / 32
def correlation : ℝ := 63 / 32
def width : ℝ := 1 / 1024
def centre : Fin 4 → ℝ := ![variance, variance, correlation, 0]

def rectangle : GramRectangle where
  lower := fun j => centre j - width
  upper := fun j => centre j + width
  consistent := by intro j; dsimp [width]; linarith

def quantization : Quantization where
  deltaR := 1 / 4096
  deltaR_pos := by norm_num
  radialLevels := 268435456
  J := 65536
  J_pos := by norm_num

theorem modes_pos : 0 < modes := by norm_num [modes]
theorem modes_ge_four : 4 ≤ modes := by norm_num [modes]
theorem modes_divisible : 4 ∣ modes := by norm_num [modes]
theorem eta_pos : 0 < eta := by norm_num [eta]
theorem eta_lt_one : eta < 1 := by norm_num [eta]
theorem thermalT_pos : 0 < thermalT := by norm_num [thermalT]
theorem confidenceU_pos : 0 < confidenceU := by norm_num [confidenceU]
theorem confidenceU_lt_half : confidenceU < (modes : ℝ) / 2 := by
  norm_num [confidenceU, modes]
theorem epsilonPA_pos : 0 < epsilonPA := by norm_num [epsilonPA]
theorem keyLength_ge_128 : 128 ≤ keyLength := by norm_num [keyLength]
theorem verificationLength_pos : 0 < verificationLength := by norm_num [verificationLength]

theorem variance_eq_source : variance = 1 / (1 - source.val ^ 2) := by
  norm_num [variance, source]

theorem correlation_eq_source : correlation = source.val / (1 - source.val ^ 2) := by
  norm_num [correlation, source]

theorem rectangle_width_pos (j : Fin 4) : rectangle.lower j < rectangle.upper j := by
  dsimp [rectangle, width]
  linarith

theorem centre_mem_rectangle : centre ∈ rectangle.region := by
  constructor <;> intro j <;> dsimp [rectangle, width] <;> linarith

theorem alice_upper_pos : 0 < rectangle.upper 0 := by
  norm_num [rectangle, centre, variance, width]

theorem bob_upper_pos : 0 < rectangle.upper 1 := by
  norm_num [rectangle, centre, variance, width]

theorem radiusMax_bound : Real.sqrt ((modes : ℝ) * rectangle.upper 1) ≤
    quantization.radiusMax := by
  apply Real.sqrt_le_iff.mpr
  norm_num [modes, rectangle, centre, variance, width, Quantization.radiusMax, quantization]

theorem kappaMinus_lower : 1 - 1 / 440 ≤ kappaMinus modes confidenceU := by
  have hs : Real.sqrt (2 * confidenceU / (modes : ℝ)) ≤ 1 / 440 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [modes, confidenceU]
  dsimp [kappaMinus]
  linarith

theorem kappaPlus_upper : kappaPlus modes confidenceU ≤ 1 + 1 / 440 + 1 / 390625 := by
  have hs : Real.sqrt (2 * confidenceU / (modes : ℝ)) ≤ 1 / 440 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [modes, confidenceU]
  have hq : confidenceU / (modes : ℝ) ≤ 1 / 390625 := by
    norm_num [modes, confidenceU]
  dsimp [kappaPlus]
  norm_num at *
  linarith

end CVQKD.Benchmark

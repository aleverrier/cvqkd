import CVQKD.HolevoScore.BenchmarkWitness
import CVQKD.Holevo.ApplicationNumbers
import CVQKD.HolevoScore.Reconstruction

/-! The fixed conservative score anchor, with Appendix O announcement precision.
All terminating decimals are exact rationals. The honest channel remains
unchanged; the arbitrary-attack security theorem fixes only protocol data. -/
noncomputable section
namespace CVQKD.HolevoScore.Application
open CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability

abbrev modes : ℕ := JointHolevoPilot.modes
abbrev cutoff : ℕ := CVQKD.HolevoApplication.cutoff
abbrev eta : ℝ := CVQKD.HolevoApplication.eta
abbrev thermalT : ℝ := CVQKD.HolevoApplication.thermalT
abbrev verificationLength : ℕ := CVQKD.HolevoApplication.verificationLength
abbrev epsilonPA : ℝ := CVQKD.HolevoApplication.epsilonPA
abbrev source := CVQKD.HolevoApplication.source
abbrev syndromeLength : ℕ := CVQKD.HolevoApplication.syndromeLength
abbrev score : Score := BenchmarkWitness.score
abbrev intercept : ℝ := BenchmarkWitness.intercept
abbrev honest : Fin 4 → ℝ := BenchmarkWitness.reference

def A : ℝ := 1001/500
def B : ℝ := 409/250
def tau : ℝ := 1183493/100000
def chiBar : ℝ := 93/250
def confidenceU : ℝ := 127
def completenessV : ℝ := 14
def energyV : ℝ := 49
def leakageKeyBudget : ℕ := 162148800
def keyLength : ℕ := 22123320

def quantization : Quantization where
  deltaR := 1 / 2 ^ 18
  deltaR_pos := by norm_num
  radialLevels := 2 ^ 34
  J := 2 ^ 22
  J_pos := by norm_num

def energyRadius : ℝ := (modes : ℝ) * (A+B)
def reconstructionAllowance : ℝ := score.reconstructionAllowance quantization A B

theorem modes_ge_four : 4 ≤ modes := CVQKD.HolevoApplication.modes_ge_four
theorem modes_pos : 0 < modes := CVQKD.HolevoApplication.modes_pos
theorem modes_divisible : 4 ∣ modes := CVQKD.HolevoApplication.modes_divisible
theorem eta_pos : 0 < eta := CVQKD.HolevoApplication.eta_pos
theorem eta_lt_one : eta < 1 := CVQKD.HolevoApplication.eta_lt_one
theorem thermalT_pos : 0 < thermalT := CVQKD.HolevoApplication.thermalT_pos
theorem epsilonPA_pos : 0 < epsilonPA := CVQKD.HolevoApplication.epsilonPA_pos
theorem verificationLength_pos : 0 < verificationLength :=
  CVQKD.HolevoApplication.verificationLength_pos
theorem confidenceU_pos : 0 < confidenceU := by norm_num [confidenceU]
theorem confidenceU_lt_half : confidenceU < (modes : ℝ)/2 := by
  norm_num [confidenceU, modes, JointHolevoPilot.modes]
theorem A_pos : 0 < A := by norm_num [A]
theorem B_pos : 0 < B := by norm_num [B]
theorem tau_pos : 0 < tau := by norm_num [tau]
theorem energyRadius_exact : energyRadius = 363800000 := by
  norm_num [energyRadius, modes, JointHolevoPilot.modes, A, B]
theorem energyRadius_pos : 0 < energyRadius := by rw [energyRadius_exact]; norm_num

theorem radial_precision : quantization.deltaR = (2 : ℝ)^(-18 : ℤ) := by
  norm_num [quantization]
theorem coefficient_precision : quantization.J = 2^22 := rfl
theorem radiusMax_exact : quantization.radiusMax = 65536 := by
  norm_num [quantization, Quantization.radiusMax]
theorem radiusMax_bound : Real.sqrt ((modes : ℝ)*B) ≤ quantization.radiusMax := by
  rw [radiusMax_exact]
  apply Real.sqrt_le_iff.mpr
  norm_num [modes, JointHolevoPilot.modes, B]

theorem example_budget : syndromeLength + keyLength = leakageKeyBudget := by
  norm_num [syndromeLength, CVQKD.HolevoApplication.syndromeLength, keyLength, leakageKeyBudget]

/-- Outward bound chosen once for the exact n,u values, not an optimized tail. -/
theorem kappaMinus_lower : (998406262254 / 1000000000000 : ℝ) ≤
    kappaMinus modes confidenceU := by
  have h : Real.sqrt (2*confidenceU/(modes : ℝ)) ≤ (1593737746 / 1000000000000 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num [modes, JointHolevoPilot.modes, confidenceU]
  unfold kappaMinus
  linarith

theorem scalar_cap_strict : intercept+tau/kappaMinus modes confidenceU <
    (371983884 / 1000000000 : ℝ) := by
  have h := div_le_div_of_nonneg_left tau_pos.le
    (by norm_num : (0 : ℝ) < 998406262254 / 1000000000000) kappaMinus_lower
  norm_num [intercept, BenchmarkWitness.intercept, tau] at h ⊢
  linarith

theorem scalar_cap : intercept+tau/kappaMinus modes confidenceU ≤ chiBar :=
  scalar_cap_strict.le.trans (by norm_num [chiBar])

theorem component_cap (Λ : CVQKD.Fock.ParameterMatrix)
    (hg : componentParameters Λ ∈ score.region modes confidenceU tau) :
    componentCovarianceHolevoBits Λ ≤ chiBar := by
  rw [← JointHolevoPilot.scalarHolevo_component]
  exact ((BenchmarkWitness.global_bound hg.1).trans
    (add_le_add_right hg.2 intercept)).trans scalar_cap

end CVQKD.HolevoScore.Application

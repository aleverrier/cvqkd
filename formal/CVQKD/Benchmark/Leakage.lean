import CVQKD.Benchmark.SecurityNumbers

/-! The primary leakage input is a literal integer. Its nominal 90 percent
interpretation uses the separately recorded, informal I8 calculation. Neither
that calculation nor a code-existence/performance assertion is imported here. -/
noncomputable section
namespace CVQKD.Benchmark

def syndromeLength : ℕ := 93788027

theorem syndromeLength_le_budget : syndromeLength ≤ syndromeBudget := by
  norm_num [syndromeLength, syndromeBudget, modes]

theorem syndromeLength_le_raw : syndromeLength ≤ 2 * modes := by
  norm_num [syndromeLength, modes]

theorem fixed_key_length_inequality :
    (keyLength : ℝ) ≤ 2 * (modes : ℝ) -
      CVQKD.Integration.certificateExponent modes chiBar thermalT -
      Real.logb 2 (CVQKD.VirtualSymmetry.deFinettiCoefficient modes cutoff eta) -
      (syndromeLength : ℝ) - (verificationLength : ℝ) -
      2 * Real.logb 2 (1 / epsilonPA) :=
  key_length_inequality syndromeLength syndromeLength_le_budget

end CVQKD.Benchmark

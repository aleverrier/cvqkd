import CVQKD.HolevoScore.Matrix

/-! The prescribed faithful reference changes only the bounding covariance.
It keeps arbitrary complex correlation and applies to every physical boundary. -/
noncomputable section
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability

def regularized (g : Fin 4 → ℝ) (epsilon : ℝ) : Fin 4 → ℝ :=
  ![g 0+epsilon,g 1+epsilon,g 2,g 3]

theorem regularized_strict {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters)
    {epsilon : ℝ} (he : 0 < epsilon) : StrictPhysical (regularized g epsilon) := by
  have hp := physical_determinant_bounds hg
  have hx := hg.1
  have hy := hg.2.1
  have hex := mul_pos he (show 0 < g 0 by linarith)
  have hey := mul_pos he (show 0 < g 1 by linarith)
  have hexx := mul_nonneg he.le (show 0 ≤ g 0-1 by linarith)
  have heyy := mul_nonneg he.le (show 0 ≤ g 1-1 by linarith)
  dsimp [StrictPhysical, regularized, determinant, corrSq] at *
  exact ⟨by linarith,by linarith,by nlinarith [sq_nonneg epsilon],by nlinarith [sq_nonneg epsilon]⟩

theorem prescribed_reference_strict {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters)
    {n : ℕ} (hn : 0 < n) : StrictPhysical (regularized g (1/Real.sqrt (n : ℝ))) :=
  regularized_strict hg (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))

end CVQKD.HolevoScore

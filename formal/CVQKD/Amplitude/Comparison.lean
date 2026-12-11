import CVQKD.Amplitude.ProtocolSharp

/-! Checked scalar comparisons with the preserved density-transfer route.
The retuning changes only analysis parameters, not the physical protocol. -/
noncomputable section
namespace CVQKD.Amplitude
open CVQKD.Integration CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.Energy

theorem amplitudeError_nonneg (t u : ℝ) : 0 ≤ amplitudeError t u := by
  unfold amplitudeError
  positivity

theorem amplitudeError_le_certificateError {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    amplitudeError t u ≤ certificateError t u := by
  have h := Real.exp_le_exp.mpr (show -t ≤ -t / 2 by linarith)
  unfold amplitudeError certificateError
  linarith

/-- Half the old thermal analysis parameter gives exactly its old component
error, with the squared-amplitude interpretation and the unchanged constants. -/
theorem amplitudeError_half_eq (t u : ℝ) :
    amplitudeError (t / 2) u = certificateError t u := by
  unfold amplitudeError certificateError
  simp only [neg_div]

/-- Fixed-parameter resource improvement, with the same exact Gamma tail. -/
theorem amplitudeResourceError_le_old (n K : ℕ) (η R t u : ℝ)
    (hc : 0 ≤ deFinettiCoefficient n K η) (ht : 0 ≤ t) :
    amplitudeResourceError n K η R (amplitudeError t u) ≤
      photonBallTail (2 * n) (K + 1) R +
        2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) +
        2 * Real.sqrt (deFinettiCoefficient n K η * certificateError t u) := by
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (amplitudeError_le_certificateError ht u) hc)
  have hq := photonBallTail_nonneg (2*n) (K+1) R
  unfold amplitudeResourceError
  linarith

/-- The complete new error never exceeds the old error at fixed parameters. -/
theorem totalError_le_old (n K r : ℕ) (η R t u εPA : ℝ)
    (hc : 0 ≤ deFinettiCoefficient n K η) (ht : 0 ≤ t) :
    amplitudeResourceError n K η R (amplitudeError t u) +
      (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 ≤
      photonBallTail (2 * n) (K + 1) R +
        2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) +
        2 * Real.sqrt (deFinettiCoefficient n K η * certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  have h := amplitudeResourceError_le_old n K η R t u hc ht
  have hv : 0 ≤ (2 : ℝ) ^ (-(r : ℤ)) := by positivity
  linarith

/-- Retuning t to half its old value also preserves the old error guarantee. -/
theorem totalError_half_le_old (n K r : ℕ) (η R t u εPA : ℝ) :
    amplitudeResourceError n K η R (amplitudeError (t / 2) u) +
      (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 ≤
      photonBallTail (2 * n) (K + 1) R +
        2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) +
        2 * Real.sqrt (deFinettiCoefficient n K η * certificateError t u) +
        2 * (2 : ℝ) ^ (-(r : ℤ)) + εPA / 2 := by
  rw [amplitudeError_half_eq]
  have hq := photonBallTail_nonneg (2*n) (K+1) R
  have hv : 0 ≤ (2 : ℝ) ^ (-(r : ℤ)) := by positivity
  unfold amplitudeResourceError
  linarith

def realKeyBudget (n m r : ℕ) (chiBar c εPA t : ℝ) : ℝ :=
  2 * (n : ℝ) - certificateExponent n chiBar t - Real.logb 2 c -
    (m : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / εPA)

/-- Exact gain in the real key budget. This is the thermal finite-size
correction, not a percentage gain in the complete protocol's key rate. -/
theorem realKeyBudget_half_gain (n m r : ℕ) (chiBar c εPA t : ℝ) :
    realKeyBudget n m r chiBar c εPA (t / 2) -
      realKeyBudget n m r chiBar c εPA t =
      (4 * (1 - 1 / Real.sqrt 2) * Real.sqrt ((n : ℝ) * t) + t / 2) / Real.log 2 := by
  unfold realKeyBudget certificateExponent
  rw [show (n : ℝ) * (t / 2) = (n : ℝ) * t / 2 by ring,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem realKeyBudget_half_le (n m r : ℕ) (chiBar c εPA : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    realKeyBudget n m r chiBar c εPA t ≤ realKeyBudget n m r chiBar c εPA (t / 2) := by
  have hs := Real.sqrt_le_sqrt (show (n : ℝ) * (t / 2) ≤ (n : ℝ) * t from
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd := div_le_div_of_nonneg_right (show 4 * Real.sqrt ((n : ℝ) * (t / 2)) + t / 2 ≤
    4 * Real.sqrt ((n : ℝ) * t) + t by linarith) hp.le
  unfold realKeyBudget certificateExponent
  linarith

end CVQKD.Amplitude

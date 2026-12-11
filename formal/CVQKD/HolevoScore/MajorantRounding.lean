import CVQKD.HolevoScore.Matrix

/-! PSD rounding transfer on the full physical domain. Matrix domination is
represented by the exact Hermitian two-by-two diagonal/determinant criterion. -/
noncomputable section
open Set
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

def Score.difference (M N : Score) : Score where
  mA := M.mA-N.mA
  mB := M.mB-N.mB
  qR := M.qR-N.qR
  qI := M.qI-N.qI

theorem Score.difference_value (M N : Score) (g : Fin 4 → ℝ) :
    (M.difference N).value g = M.value g-N.value g := by
  dsimp [Score.difference,Score.value]
  ring

theorem Score.quadratic_nonneg (M : Score) (hM : M.psd) (a b c : ℝ) :
    0 ≤ M.mA*a^2+M.mB*(b^2+c^2)+M.qR*a*b+M.qI*a*c := by
  by_cases hz : M.mB = 0
  · have hq := hM.2.2
    rw [hz] at hq
    have hR : M.qR=0 := by nlinarith [hq,sq_nonneg M.qI]
    have hI : M.qI=0 := by nlinarith [hq,sq_nonneg M.qR]
    simpa [hz,hR,hI] using mul_nonneg hM.1 (sq_nonneg a)
  · have hB : 0 < M.mB := lt_of_le_of_ne hM.2.1 (Ne.symm hz)
    have hres : 0 ≤ M.mA-(M.qR^2+M.qI^2)/(4*M.mB) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < 4*M.mB)).mpr
      nlinarith [hM.2.2]
    have he : M.mA*a^2+M.mB*(b^2+c^2)+M.qR*a*b+M.qI*a*c =
        M.mB*((b+M.qR*a/(2*M.mB))^2+(c+M.qI*a/(2*M.mB))^2)+
        (M.mA-(M.qR^2+M.qI^2)/(4*M.mB))*a^2 := by
      field_simp
      ring
    rw [he]
    positivity

theorem Score.value_nonneg_physical (M : Score) (hM : M.psd)
    {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) : 0 ≤ M.value g := by
  have hx : 0 < g 0 := by linarith [hg.1]
  have hQ : 0 ≤ determinant g := by linarith [(physical_determinant_bounds hg).1]
  have hquad := M.quadratic_nonneg hM (g 0) (g 2) (g 3)
  have hprod := mul_nonneg hM.2.1 hQ
  have hm : 0 ≤ g 0*M.value g := by
    dsimp [Score.value,determinant,corrSq] at *
    nlinarith only [hquad,hprod]
  exact nonneg_of_mul_nonneg_right hm hx

/-- Upward intercept and PSD matrix difference preserve the proved witness.
No entrywise rounding rule or external numerical assertion is assumed. -/
theorem rounded_global_affine_majorant {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (M : Score) (c : ℝ) (hc : referenceIntercept s ≤ c)
    (hM : (M.difference (referenceScore s)).psd)
    {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) : scalarHolevo g ≤ c+M.value g := by
  have h := global_affine_majorant hs hg
  have hd := (M.difference (referenceScore s)).value_nonneg_physical hM hg
  rw [Score.difference_value] at hd
  linarith

end CVQKD.HolevoScore

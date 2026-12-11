import CVQKD.HolevoScore.MajorantGradient
import CVQKD.HolevoScore.CovarianceMatrix
import CVQKD.HolevoScore.QuadraticForm
import CVQKD.HolevoScore.Reconstruction

/-! Exact v0.35 change of scale. The positive Holevo multiplier is retained;
normalisation does not round any quotient or change any passing event. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation
  CVQKD.VirtualSymmetry JointHolevoPilot

/-- Division of every coefficient by the same scale. -/
def Score.rescale (M : Score) (k : ℝ) : Score where
  mA := M.mA / k
  mB := M.mB / k
  qR := M.qR / k
  qI := M.qI / k

/-- The Bob coefficient is the retained positive Holevo multiplier. -/
def Score.normalized (M : Score) : Score := M.rescale M.mB

def Score.prediction (M : Score) : ℂ := ⟨-M.qR / (2*M.mB), -M.qI / (2*M.mB)⟩

def Score.penalty (M : Score) : ℝ := M.mA/M.mB - ‖M.prediction‖^2

/-- Matrix coefficients of the literal residual-energy score. -/
def residualScore (a : ℂ) (δ : ℝ) : Score where
  mA := δ + ‖a‖^2
  mB := 1
  qR := -2*a.re
  qI := -2*a.im

/-- The main-text statistic, on the original continuous record. -/
def residualStatistic (n : ℕ) (a : ℂ) (δ : ℝ) (X Y : Outcome n) : ℝ :=
  (‖Y-a • X‖^2 + δ*‖X‖^2)/(n : ℝ)

/-- Its exact linear expression in the Gaussian moments. -/
def residualMean (a : ℂ) (δ : ℝ) (g : Fin 4 → ℝ) : ℝ :=
  g 1 + ‖a‖^2*g 0 - 2*(conj a * (⟨g 2,g 3⟩ : ℂ)).re + δ*g 0

theorem Score.rescale_value (M : Score) (k : ℝ) (g : Fin 4 → ℝ) :
    (M.rescale k).value g = M.value g / k := by
  dsimp [Score.rescale,Score.value]
  ring

theorem Score.rescale_psd (M : Score) (hM : M.psd) {k : ℝ} (hk : 0 < k) :
    (M.rescale k).psd := by
  refine ⟨div_nonneg hM.1 hk.le, div_nonneg hM.2.1 hk.le, ?_⟩
  change (M.qR/k)^2+(M.qI/k)^2 ≤ 4*(M.mA/k)*(M.mB/k)
  rw [div_pow,div_pow,← add_div]
  calc
    _ ≤ (4*M.mA*M.mB)/k^2 := div_le_div_of_nonneg_right hM.2.2 (sq_nonneg k)
    _ = _ := by ring

theorem Score.normalized_psd (M : Score) (hM : M.psd) (hB : 0 < M.mB) :
    M.normalized.psd := M.rescale_psd hM hB

theorem Score.normalized_bob (M : Score) (hB : 0 < M.mB) : M.normalized.mB = 1 :=
  div_self hB.ne'

theorem Score.normalized_nonzero (M : Score) (hM : M.psd) (hB : 0 < M.mB) :
    0 < M.normalized.mA+M.normalized.mB := by
  rw [M.normalized_bob hB]
  have hA := (M.normalized_psd hM hB).1
  linarith

theorem Score.prediction_norm_sq (M : Score) :
    ‖M.prediction‖^2 = (M.qR^2+M.qI^2)/(4*M.mB^2) := by
  simp only [Score.prediction,Complex.sq_norm,Complex.normSq_mk]
  ring

theorem Score.penalty_formula (M : Score) :
    M.penalty = M.mA/M.mB-(M.qR^2+M.qI^2)/(4*M.mB^2) := by
  rw [Score.penalty,M.prediction_norm_sq]

theorem Score.penalty_nonneg (M : Score) (hM : M.psd) (hB : 0 < M.mB) :
    0 ≤ M.penalty := by
  rw [M.penalty_formula]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity : 0 < 4*M.mB^2)).mpr
  have he : M.mA/M.mB*(4*M.mB^2) = 4*M.mA*M.mB := by
    field_simp
  rw [he]
  exact hM.2.2

theorem Score.normalized_eq_residual (M : Score) (hB : 0 < M.mB) :
    M.normalized = residualScore M.prediction M.penalty := by
  unfold Score.normalized Score.rescale residualScore Score.penalty Score.prediction
  congr 1
  · ring
  · exact div_self hB.ne'
  · ring
  · ring

theorem residualScore_psd (a : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (residualScore a δ).psd := by
  refine ⟨add_nonneg hδ (sq_nonneg _),by norm_num [residualScore],?_⟩
  dsimp [residualScore]
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith

theorem residualScore_value (a : ℂ) (δ : ℝ) (g : Fin 4 → ℝ) :
    (residualScore a δ).value g = residualMean a δ g := by
  simp only [residualScore,Score.value,residualMean,Complex.mul_re,Complex.conj_re,
    Complex.conj_im]
  ring

/-- Literal norm expansion with the manuscript's conjugate correlation convention. -/
theorem residualScore_empirical (n : ℕ) (a : ℂ) (δ : ℝ) (X Y : Outcome n) :
    (residualScore a δ).value (CVQKD.Parallel.Reconciliation.empiricalGram n X Y) =
      residualStatistic n a δ X Y := by
  have h : ‖Y-a • X‖^2 = ‖a‖^2*‖X‖^2 -
      2*(conj a * inner ℂ X Y).re + ‖Y‖^2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),norm_smul,mul_pow,inner_smul_left]
    rfl
  rw [residualStatistic,h]
  simp only [residualScore,Score.value,CVQKD.Parallel.Reconciliation.empiricalGram,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem Score.normalized_value (M : Score) (g : Fin 4 → ℝ) :
    M.normalized.value g = M.value g/M.mB := M.rescale_value M.mB g

theorem Score.normalized_mean (M : Score) (hB : 0 < M.mB) (g : Fin 4 → ℝ) :
    residualMean M.prediction M.penalty g = M.value g/M.mB := by
  rw [← residualScore_value,← M.normalized_eq_residual hB,M.normalized_value]

theorem Score.normalized_statistic (M : Score) (hB : 0 < M.mB)
    (n : ℕ) (X Y : Outcome n) :
    residualStatistic n M.prediction M.penalty X Y =
      M.value (CVQKD.Parallel.Reconciliation.empiricalGram n X Y)/M.mB := by
  rw [← residualScore_empirical,← M.normalized_eq_residual hB,M.normalized_value]

theorem Score.rescale_upper (M : Score) {k : ℝ} (hk : 0 < k)
    (a b r i ε : ℝ) :
    (M.rescale k).upper a b r i ε = M.upper a b r i ε/k := by
  dsimp [Score.rescale,Score.upper]
  rw [abs_div,abs_div,abs_of_pos hk]
  ring

theorem Score.rescale_reconstructionAllowance (M : Score) {k : ℝ} (hk : 0 < k)
    (q : Quantization) (A B : ℝ) :
    (M.rescale k).reconstructionAllowance q A B = M.reconstructionAllowance q A B/k := by
  dsimp [Score.rescale,Score.reconstructionAllowance]
  rw [abs_div,abs_div,abs_of_pos hk]
  ring

theorem Score.rescale_acceptance (M : Score) {k : ℝ} (hk : 0 < k)
    (n : ℕ) (A B tau : ℝ) :
    (M.rescale k).acceptance n A B (tau/k) = M.acceptance n A B tau := by
  ext p
  simp only [Score.acceptance,Set.mem_ofPred_eq,M.rescale_value,div_le_div_iff_of_pos_right hk]

theorem Score.rescale_region (M : Score) {k : ℝ} (hk : 0 < k)
    (n : ℕ) (u tau : ℝ) :
    (M.rescale k).region n u (tau/k) = M.region n u tau := by
  ext g
  simp only [Score.region,Set.mem_ofPred_eq,M.rescale_value]
  rw [div_right_comm tau k,div_le_div_iff_of_pos_right hk]

theorem normalized_holevo_cap (c k tau κ : ℝ) (hk : 0 < k) :
    c+k*(tau/k)/κ = c+tau/κ := by
  field_simp

/-- Strictly positive Bob tangent coefficient, derived from the integral witness. -/
theorem explicitGradient_bob_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < (explicitGradient s).mB := by
  rw [← referenceScore_eq_explicitGradient hs]
  exact div_pos (natsReferenceScore_bob_pos hs) (Real.log_pos (by norm_num))

theorem rounded_bob_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (M : Score) (hround : (M.difference (explicitGradient s)).psd) : 0 < M.mB := by
  have hb := hround.2.1
  dsimp [Score.difference] at hb
  linarith [explicitGradient_bob_pos hs]

/-- Normalisation retains the scale of the actual global tangent bound. -/
theorem normalized_global_affine_majorant {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ explicitIntercept s+(explicitGradient s).mB *
      (explicitGradient s).normalized.value g := by
  rw [Score.normalized_value,mul_div_cancel₀ _ (explicitGradient_bob_pos hs).ne']
  exact explicit_global_affine_majorant hs hg

/-- The symbolic PSD rounding condition is imposed on the weighted matrix. -/
theorem normalized_rounded_global_affine_majorant {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (M : Score) (c : ℝ) (hc : explicitIntercept s ≤ c)
    (hround : (M.difference (explicitGradient s)).psd) (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ c+M.mB*M.normalized.value g := by
  rw [M.normalized_value,mul_div_cancel₀ _ (rounded_bob_pos hs M hround).ne']
  exact rounded_explicit_global_affine_majorant hs M c hc hround hg

/-- The selected normalised region supplies the original, unchanged Holevo cap. -/
theorem normalized_region_holevo_bound {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (M : Score) (c : ℝ) (hc : explicitIntercept s ≤ c)
    (hround : (M.difference (explicitGradient s)).psd)
    (n : ℕ) (u tau chiBar : ℝ)
    (hcap : c+M.mB*tau/kappaMinus n u ≤ chiBar)
    (hg : g ∈ M.normalized.region n u tau) : scalarHolevo g ≤ chiBar := by
  have hB := rounded_bob_pos hs M hround
  have h := normalized_rounded_global_affine_majorant hs M c hc hround hg.1
  have hb := mul_le_mul_of_nonneg_left hg.2 hB.le
  apply h.trans
  apply le_trans (add_le_add_right hb c)
  simpa only [mul_div_assoc] using hcap

/-- Multiplication by the retained Holevo multiplier, for normalized protocols. -/
def Score.scale (M : Score) (k : ℝ) : Score where
  mA := k*M.mA
  mB := k*M.mB
  qR := k*M.qR
  qI := k*M.qI

theorem Score.scale_value (M : Score) (k : ℝ) (g : Fin 4 → ℝ) :
    (M.scale k).value g = k*M.value g := by
  dsimp [Score.scale,Score.value]
  ring

theorem Score.scale_psd (M : Score) (hM : M.psd) {k : ℝ} (hk : 0 ≤ k) :
    (M.scale k).psd := by
  refine ⟨mul_nonneg hk hM.1,mul_nonneg hk hM.2.1,?_⟩
  have h := mul_le_mul_of_nonneg_left hM.2.2 (sq_nonneg k)
  dsimp [Score.scale]
  nlinarith only [h]

theorem Score.scale_nonzero (M : Score) (hne : 0 < M.mA+M.mB)
    {k : ℝ} (hk : 0 < k) : 0 < (M.scale k).mA+(M.scale k).mB := by
  simpa only [Score.scale,mul_add] using mul_pos hk hne

theorem Score.scale_upper (M : Score) {k : ℝ} (hk : 0 ≤ k)
    (a b r i ε : ℝ) :
    (M.scale k).upper a b r i ε = k*M.upper a b r i ε := by
  dsimp [Score.scale,Score.upper]
  rw [abs_mul,abs_mul,abs_of_nonneg hk]
  ring

theorem Score.scale_reconstructionAllowance (M : Score) {k : ℝ} (hk : 0 ≤ k)
    (q : Quantization) (A B : ℝ) :
    (M.scale k).reconstructionAllowance q A B = k*M.reconstructionAllowance q A B := by
  dsimp [Score.scale,Score.reconstructionAllowance]
  rw [abs_mul,abs_mul,abs_of_nonneg hk]
  ring

theorem Score.scale_acceptance (M : Score) {k : ℝ} (hk : 0 < k)
    (n : ℕ) (A B tau : ℝ) :
    (M.scale k).acceptance n A B (k*tau) = M.acceptance n A B tau := by
  ext p
  simp only [Score.acceptance,Set.mem_ofPred_eq,M.scale_value,mul_le_mul_iff_right₀ hk]

theorem Score.scale_region (M : Score) {k : ℝ} (hk : 0 < k)
    (n : ℕ) (u tau : ℝ) :
    (M.scale k).region n u (k*tau) = M.region n u tau := by
  ext g
  simp only [Score.region,Set.mem_ofPred_eq,M.scale_value,mul_div_assoc,mul_le_mul_iff_right₀ hk]

theorem Score.scale_rescale (M : Score) {k : ℝ} (hk : k ≠ 0) :
    (M.scale k).rescale k = M := by
  cases M
  simp [Score.scale,Score.rescale,hk]

theorem Score.rescale_scale (M : Score) {k : ℝ} (hk : k ≠ 0) :
    (M.rescale k).scale k = M := by
  cases M
  simp [Score.scale,Score.rescale,← mul_div_assoc,hk]

/-- The weighted rounding certificate gives the cap for an arbitrary normalized test. -/
theorem scaled_region_holevo_bound {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (M : Score) (k : ℝ) (hk : 0 < k)
    (c : ℝ) (hc : explicitIntercept s ≤ c)
    (hround : ((M.scale k).difference (explicitGradient s)).psd)
    (n : ℕ) (u tau chiBar : ℝ)
    (hcap : c+k*tau/kappaMinus n u ≤ chiBar)
    (hg : g ∈ M.region n u tau) : scalarHolevo g ≤ chiBar := by
  have h := rounded_explicit_global_affine_majorant hs (M.scale k) c hc hround hg.1
  rw [M.scale_value] at h
  have hb := mul_le_mul_of_nonneg_left hg.2 hk.le
  apply h.trans
  apply le_trans (add_le_add_right hb c)
  simpa only [mul_div_assoc] using hcap

end CVQKD.HolevoScore

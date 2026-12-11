import CVQKD.Finite.Contraction
import QuantumInfo.ForMathlib.HermitianMat.CFC
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import CVQKD.Continuous.MeasurableSpace

/-! # A measurable finite-register filter

The filter is explicit: `sqrt(A) * cfc (fun t => t⁻¹) (sqrt(S))`, with reciprocal
zero at zero. Measurability is proved using the continuous scalar regularizers
`t / (t² + (j+1)⁻¹)` and the finite spectral-sum formula. This uses no measurable
choice of eigenvectors or of pointwise contractions. The previously checked
pointwise contraction is used only to establish the properties of this fixed
Borel formula. No invertibility, commutativity, or local trace bound is assumed.
-/

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter MeasureTheory
namespace CVQKD.Continuous
variable {n Y : Type*} [Fintype n] [DecidableEq n]

private def inverseRegularizer (j : ℕ) (t : ℝ) : ℝ :=
  t / (t ^ 2 + (j + 1 : ℝ)⁻¹)

private theorem inverseRegularizer_continuous (j : ℕ) :
    Continuous (inverseRegularizer j) := by
  unfold inverseRegularizer
  apply continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
  intro x
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (inv_pos.mpr (by positivity)))

private theorem inverseRegularizer_tendsto (t : ℝ) :
    Tendsto (fun j => inverseRegularizer j t) atTop (nhds t⁻¹) := by
  by_cases ht : t = 0
  · subst t
    simp [inverseRegularizer]
  have hε : Tendsto (fun j : ℕ => (j + 1 : ℝ)⁻¹) atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := (tendsto_const_nhds (x := t)).div
    ((tendsto_const_nhds (x := t ^ 2)).add hε) (by simpa using pow_ne_zero 2 ht)
  convert h using 1
  · rfl
  · simp only [add_zero]
    field_simp

private theorem cfc_inverseRegularizer_tendsto (B : HermitianMat n ℂ) :
    Tendsto (fun j => B.cfc (inverseRegularizer j)) atTop (nhds (B.cfc (·⁻¹))) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun j => (B.cfc (inverseRegularizer j)).mat) atTop
    (nhds (B.cfc (·⁻¹)).mat)
  simp_rw [HermitianMat.cfc_toMat_eq_sum_smul_proj]
  exact tendsto_finsetSum _ fun i _ => (inverseRegularizer_tendsto _).smul tendsto_const_nhds

/-- The finite spectral reciprocal is Borel measurable, including at zero eigenvalues. -/
theorem measurable_cfc_inv :
    Measurable (fun B : HermitianMat n ℂ => B.cfc (·⁻¹)) := by
  let : TopologicalSpace.PseudoMetrizableSpace (HermitianMat n ℂ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace {M : Matrix n n ℂ // M.IsHermitian})
  apply measurable_of_tendsto_metrizable
    (f := fun j B => B.cfc (inverseRegularizer j))
  · intro j
    exact (HermitianMat.cfc_continuous (inverseRegularizer_continuous j)).measurable
  · exact tendsto_pi_nhds.mpr cfc_inverseRegularizer_tendsto

/-- A single explicit spectral filter. The reciprocal of the zero eigenvalue is zero.
The use of `cfc Real.sqrt` makes this definition Borel on all Hermitian inputs. -/
def canonicalFilter (A S : HermitianMat n ℂ) : Matrix n n ℂ :=
  (A.cfc Real.sqrt).mat * ((S.cfc Real.sqrt).cfc (·⁻¹)).mat

/-- No pointwise selection is involved: this is a composition of Borel maps. -/
theorem measurable_canonicalFilter [MeasurableSpace Y]
    (A S : Y → HermitianMat n ℂ) (hA : Measurable A) (hS : Measurable S) :
    Measurable (fun y => canonicalFilter (A y) (S y)) := by
  unfold canonicalFilter
  have hsqrt := (HermitianMat.cfc_continuous Real.continuous_sqrt (d := n)).measurable
  have hmat := (HermitianMat.continuous_mat (n := n) (α := ℂ)).measurable
  exact (hmat.comp (hsqrt.comp hA)).mul
    (hmat.comp (measurable_cfc_inv.comp (hsqrt.comp hS)))

set_option maxHeartbeats 800000 in
private theorem hermitian_sqrt_eq (A : HermitianMat n ℂ) (hA : 0 ≤ A) :
    (A.cfc Real.sqrt).mat = CFC.sqrt A.mat := by
  change cfc Real.sqrt A.mat = CFC.sqrt A.mat
  rw [CFC.sqrt_eq_real_sqrt (A.mat) (show 0 ≤ A.mat from hA)]
  exact (cfcₙ_eq_cfc (f := Real.sqrt) (a := A.mat)).symm

private theorem support_factor (B : HermitianMat n ℂ) :
    let P := B.mat * (B.cfc (·⁻¹)).mat
    0 ≤ P ∧ P ≤ 1 ∧ P * B.mat = B.mat := by
  dsimp
  have he : B.mat * (B.cfc (·⁻¹)).mat = cfc (fun t : ℝ => t * t⁻¹) B.mat := by
    rw [cfc_mul, cfc_id' ℝ B.mat]
    rfl
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · apply cfc_nonneg
    intro x _
    by_cases hx : x = 0 <;> simp [hx]
  · apply cfc_le_one
    intro x _
    by_cases hx : x = 0 <;> simp [hx]
  · calc
      cfc (fun t : ℝ => t * t⁻¹) B.mat * B.mat =
          cfc (fun t : ℝ => t * t⁻¹) B.mat * cfc (fun t : ℝ => t) B.mat := by
            rw [cfc_id' ℝ B.mat]
      _ = cfc (fun t : ℝ => t * t⁻¹ * t) B.mat := (cfc_mul _ _ _).symm
      _ = cfc (fun t : ℝ => t) B.mat := by
        apply cfc_congr
        intro x _
        by_cases hx : x = 0 <;> simp [hx]
      _ = B.mat := cfc_id' ℝ B.mat


/-- The measurable filter is contractive and exactly maps the square roots,
with no nonsingularity or commutativity assumption. -/
theorem canonicalFilter_spec (A S : HermitianMat n ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) :
    star (canonicalFilter A S) * canonicalFilter A S ≤ 1 ∧
      canonicalFilter A S * CFC.sqrt S.mat = CFC.sqrt A.mat := by
  have hS : 0 ≤ S := hA.trans hAS
  let B := S.cfc Real.sqrt
  let P := B.mat * (B.cfc (·⁻¹)).mat
  obtain ⟨hP0, hP1, hPB⟩ := support_factor B
  obtain ⟨L₀, hL₀, hfactor⟩ := CVQKD.exists_sqrt_contraction A.mat S.mat hA hAS
  have hB : B.mat = CFC.sqrt S.mat := hermitian_sqrt_eq S hS
  have he : canonicalFilter A S = L₀ * P := by
    unfold canonicalFilter
    rw [hermitian_sqrt_eq A hA, ← hfactor]
    change (L₀ * CFC.sqrt S.mat) * (B.cfc (·⁻¹)).mat = L₀ * (B.mat * (B.cfc (·⁻¹)).mat)
    rw [hB, mul_assoc]
  have hnL₀ : ‖L₀‖ ≤ 1 := by
    have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg (star L₀ * L₀)).mpr hL₀
    rw [CStarRing.norm_star_mul_self] at hn
    nlinarith [norm_nonneg L₀]
  have hnP : ‖P‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg P hP0).mpr hP1
  have hnL : ‖canonicalFilter A S‖ ≤ 1 := by
    rw [he]
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg P, norm_nonneg L₀])
  constructor
  · apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg (canonicalFilter A S)]
  · rw [he, ← hB, mul_assoc, hPB, hB, hfactor]

end CVQKD.Continuous

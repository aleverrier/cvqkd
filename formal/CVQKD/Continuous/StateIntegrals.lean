import CVQKD.Finite.Defect
import CVQKD.Continuous.MeasurableFilter
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Continuous finite-matrix operations and Bochner integral adapters.
The norm comparison uses the Hilbert–Schmidt norm already supplied by
`HermitianMat`; the actual trace norm bounds it with constant one. -/

set_option backward.isDefEq.respectTransparency false

open scoped ComplexOrder MatrixOrder RealInnerProductSpace
open MeasureTheory Matrix
namespace CVQKD.Continuous
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Trace is the existing real inner-product functional against identity. -/
noncomputable def traceCLM : HermitianMat n ℂ →L[ℝ] ℝ :=
  innerSL ℝ (1 : HermitianMat n ℂ)

@[simp] theorem traceCLM_apply (A : HermitianMat n ℂ) : traceCLM A = A.trace :=
  HermitianMat.one_inner A

theorem continuous_trace : Continuous (fun A : HermitianMat n ℂ => A.trace) :=
  by
    convert (traceCLM (n := n)).continuous using 1
    ext A
    exact (traceCLM_apply A).symm

theorem continuous_traceNorm : Continuous (fun A : HermitianMat n ℂ => A.mat.traceNorm) := by
  have hc := HermitianMat.cfc_continuous (d := n) (show Continuous (fun t : ℝ => |t|) from continuous_abs)
  have ht : ∀ A : HermitianMat n ℂ, A.mat.traceNorm = (A.cfc (fun t => |t|)).trace := by
    intro A
    rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H, HermitianMat.trace_cfc_eq]
    rfl
  simp_rw [ht]
  exact continuous_trace.comp hc

/-- The Bochner norm is bounded by the actual trace norm; no dimension constant. -/
theorem norm_le_traceNorm (A : HermitianMat n ℂ) : ‖A‖ ≤ A.mat.traceNorm := by
  apply (sq_le_sq₀ (norm_nonneg A) (Matrix.traceNorm_nonneg A.mat)).mp
  rw [HermitianMat.norm_eq_sum_eigenvalues_sq,
    Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |A.H.eigenvalues i|) (by intros; positivity)
  simp only [sq_abs] at h
  convert h using 1
  rfl

noncomputable def filterCLM (L : Matrix n n ℂ) :
    HermitianMat n ℂ →L[ℝ] HermitianMat n ℂ :=
  (HermitianMat.conjLinear ℝ L).toContinuousLinearMap

@[simp] theorem filterCLM_apply (L : Matrix n n ℂ) (A : HermitianMat n ℂ) :
    filterCLM L A = A.conj L := rfl

omit [DecidableEq n] in
theorem continuous_filter :
    Continuous (fun p : Matrix n n ℂ × HermitianMat n ℂ => p.2.conj p.1) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Matrix n n ℂ × HermitianMat n ℂ =>
    p.1 * p.2.mat * p.1.conjTranspose)
  exact (continuous_fst.mul (HermitianMat.continuous_mat.comp continuous_snd)).mul
    continuous_fst.matrix_conjTranspose

/-- Positive-part formation is continuous on the fixed finite register. -/
theorem continuous_posPart : Continuous (fun A : HermitianMat n ℂ => A⁺) := by
  change Continuous (fun A : HermitianMat n ℂ => A.cfc (fun x : ℝ => max x 0))
  exact HermitianMat.cfc_continuous (by fun_prop)

/-- The explicit filter is Borel on the entire pair of Hermitian input spaces. -/
theorem measurable_canonicalFilter_pair :
    Measurable (fun p : HermitianMat n ℂ × HermitianMat n ℂ => canonicalFilter p.1 p.2) :=
  measurable_canonicalFilter _ _ measurable_fst measurable_snd

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- Borel composition suffices for the explicit filter even when input fields
are specified only up to almost-everywhere strong measurability. -/
theorem aestronglyMeasurable_canonicalFilter
    {A S : Z → HermitianMat n ℂ}
    (hA : AEStronglyMeasurable A μ) (hS : AEStronglyMeasurable S μ) :
    AEStronglyMeasurable (fun z => canonicalFilter (A z) (S z)) μ := by
  let : SecondCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  exact (measurable_canonicalFilter_pair.comp_aemeasurable
    (hA.prodMk hS).aemeasurable).aestronglyMeasurable

theorem integrable_trace {f : Z → HermitianMat n ℂ} (hf : Integrable f μ) :
    Integrable (fun z => (f z).trace) μ := by simpa only [traceCLM_apply] using (traceCLM (n := n)).integrable_comp hf

theorem trace_integral {f : Z → HermitianMat n ℂ} (hf : Integrable f μ) :
    (∫ z, f z ∂μ).trace = ∫ z, (f z).trace ∂μ :=
  by simpa only [traceCLM_apply] using ((traceCLM (n := n)).integral_comp_comm hf).symm

theorem filter_integral {f : Z → HermitianMat n ℂ} (hf : Integrable f μ)
    (L : Matrix n n ℂ) :
    (∫ z, f z ∂μ).conj L = ∫ z, (f z).conj L ∂μ :=
  ((filterCLM L).integral_comp_comm hf).symm
end CVQKD.Continuous
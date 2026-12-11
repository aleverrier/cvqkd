import CVQKD.Components.ComplexGaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact two-coordinate quadratic Gaussian integral in ordinary complex volume.
This is scalar integration infrastructure, with no Gaussian observation premise. -/
noncomputable section
open scoped ComplexConjugate
open MeasureTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components

/-- A real positive quadratic-exponential kernel. -/
def quadraticGaussian (A B : ℝ) (h : ℂ) (x y : ℂ) : ℝ :=
  Real.exp (-A * ‖x‖ ^ 2 - B * ‖y‖ ^ 2 + 2 * (conj x * h * y).re)

private theorem quadraticGaussian_split (A B : ℝ) (h x y : ℂ) :
    quadraticGaussian A B h x y = Real.exp (-B * ‖y‖ ^ 2) *
      Real.exp (-A * ‖x‖ ^ 2 + 2 * (conj x * (h * y)).re) := by
  rw [quadraticGaussian, ← Real.exp_add]
  congr 1
  rw [mul_assoc]
  ring

/-- Exact integral of the first coordinate before Fubini is used. -/
theorem integral_quadraticGaussian_first {A : ℝ} (hA : 0 < A) (B : ℝ) (h y : ℂ) :
    (∫ x : ℂ, quadraticGaussian A B h x y) =
      (Real.pi / A) * Real.exp (-(B - ‖h‖ ^ 2 / A) * ‖y‖ ^ 2) := by
  simp_rw [quadraticGaussian_split]
  rw [integral_const_mul, integral_realGaussian hA]
  simp only [norm_mul, mul_pow]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Absolute integrability follows from the positive Schur complement. -/
theorem integrable_quadraticGaussian {A B : ℝ} (h : ℂ)
    (hA : 0 < A) (hB : 0 < B - ‖h‖ ^ 2 / A) :
    Integrable (fun p : ℂ × ℂ => quadraticGaussian A B h p.1 p.2) := by
  rw [Measure.volume_eq_prod]
  have hc : Continuous (fun p : ℂ × ℂ => quadraticGaussian A B h p.1 p.2) := by
    unfold quadraticGaussian
    fun_prop
  apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun y => by
      simp_rw [quadraticGaussian_split]
      exact (integrable_realGaussian hA (h * y)).const_mul _)
  · have hn (x y : ℂ) : ‖quadraticGaussian A B h x y‖ =
        quadraticGaussian A B h x y := Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hn, integral_quadraticGaussian_first hA]
    have hi := (integrable_realGaussian hB (0 : ℂ)).const_mul (Real.pi / A)
    simpa only [mul_zero, Complex.zero_re, add_zero] using hi

/-- Exact full quadratic Gaussian integral; both measures are literal volume. -/
theorem integral_quadraticGaussian {A B : ℝ} (h : ℂ)
    (hA : 0 < A) (hB : 0 < B - ‖h‖ ^ 2 / A) :
    (∫ p : ℂ × ℂ, quadraticGaussian A B h p.1 p.2) =
      (Real.pi / A) * (Real.pi / (B - ‖h‖ ^ 2 / A)) := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod_symm _ (by
    simpa only [Measure.volume_eq_prod] using integrable_quadraticGaussian h hA hB)]
  simp_rw [integral_quadraticGaussian_first hA]
  rw [integral_const_mul]
  have hi := integral_realGaussian hB (0 : ℂ)
  simpa only [mul_zero, Complex.zero_re, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, Real.exp_zero, mul_one] using congrArg (fun q => (Real.pi / A) * q) hi

end CVQKD.Parallel.Probability

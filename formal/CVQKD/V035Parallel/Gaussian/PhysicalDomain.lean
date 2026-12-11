import CVQKD.HolevoScore.CovarianceMatrix
import CVQKD.HolevoScore.Regularization

/-! The v0.35 complex-moment interface. These definitions retain both components
of E[conj X * Y], the original vacuum convention, and the existing Holevo
function. They do not posit an entropy or Gaussian-law identification. -/
noncomputable section
open scoped ComplexOrder Matrix
namespace CVQKD.V035Parallel.Gaussian
open CVQKD.HolevoScore CVQKD.Parallel.Probability JointHolevoPilot CVQKD.Components

/-- Coordinates in the original four-real-moment domain, without phase alignment. -/
def moments (x y : ℝ) (z : ℂ) : Fin 4 → ℝ := ![x, y, z.re, z.im]

def Physical (x y : ℝ) (z : ℂ) : Prop := moments x y z ∈ physicalParameters

/-- The actual, pre-existing covariance Holevo expression, in bits. -/
def holevo (x y : ℝ) (z : ℂ) : ℝ := scalarHolevo (moments x y z)

theorem corrSq_moments (x y : ℝ) (z : ℂ) : corrSq (moments x y z) = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [corrSq, moments, Complex.normSq_apply, pow_two]

theorem determinant_moments (x y : ℝ) (z : ℂ) :
    determinant (moments x y z) = x * y - ‖z‖ ^ 2 := by
  rw [determinant, corrSq_moments]
  rfl

theorem physical_iff (x y : ℝ) (z : ℂ) :
    Physical x y z ↔ 1 ≤ x ∧ 1 ≤ y ∧
      ‖z‖ ^ 2 ≤ (x - 1) * y ∧ ‖z‖ ^ 2 ≤ x * (y - 1) := by
  rw [← corrSq_moments x y z]
  exact physical_iff_two_determinants (moments x y z)

theorem physical_iff_determinant (x y : ℝ) (z : ℂ) :
    Physical x y z ↔ 1 ≤ x ∧ 1 ≤ y ∧ max x y ≤ x * y - ‖z‖ ^ 2 := by
  rw [physical_iff, max_le_iff]
  constructor <;> rintro ⟨hx, hy, ha, hb⟩ <;>
    exact ⟨hx, hy, by nlinarith, by nlinarith⟩

theorem physical_iff_matrix (x y : ℝ) (z : ℂ) :
    Physical x y z ↔
      (covarianceMatrix (moments x y z) - aliceVacuumMatrix).PosSemidef ∧
      (covarianceMatrix (moments x y z) - bobVacuumMatrix).PosSemidef :=
  physical_iff_covarianceMatrix_vacuum_psd _

theorem covariance_complex_entries (x y : ℝ) (z : ℂ) :
    covarianceMatrix (moments x y z) = !![(x : ℂ), z; star z, (y : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [covarianceMatrix, moments]

/-- The three thermal occupations in v0.35, including pure/vacuum boundaries. -/
theorem holevo_entropy_formula {x y : ℝ} {z : ℂ} (hg : Physical x y z) :
    holevo x y z =
      (bosonicEntropyNats ((Real.sqrt ((x + y - 1)^2 - 4 * ‖z‖^2) + x-y-1)/2) +
       bosonicEntropyNats ((Real.sqrt ((x + y - 1)^2 - 4 * ‖z‖^2) - x+y-1)/2) -
       bosonicEntropyNats ((x*y-‖z‖^2)/y-1)) / Real.log 2 := by
  rw [← corrSq_moments x y z]
  exact scalarHolevo_eq_occupations hg

theorem thermal_occupations_nonnegative {x y : ℝ} {z : ℂ} (hg : Physical x y z) :
    0 ≤ occupationFirst (moments x y z) ∧
    0 ≤ occupationSecond (moments x y z) ∧
    0 ≤ occupationConditional (moments x y z) := occupations_nonneg hg

/-- Literal equality to the covariance expression used for optical components. -/
theorem holevo_component (Λ : CVQKD.Fock.ParameterMatrix) :
    holevo (CVQKD.Components.aliceVariance Λ) (CVQKD.Components.bobVariance Λ)
      (CVQKD.Components.recordedCorrelation Λ) = componentCovarianceHolevoBits Λ :=
  scalarHolevo_component Λ

/-- Entropy of the literal geometric thermal spectrum with mean occupation N.
The zero-occupation case uses the genuine vacuum weights. -/
def thermalSpectralEntropy (N : ℝ) : ℝ :=
  ∑' k : ℕ, thermalWeight (N / (N+1)) k *
    (-Real.log (thermalWeight (N / (N+1)) k))

theorem thermalSpectralEntropy_eq {N : ℝ} (hN : 0 ≤ N) :
    thermalSpectralEntropy N = bosonicEntropyNats N := by
  have hp : 0 < N+1 := by linarith
  have h0 : 0 ≤ N/(N+1) := div_nonneg hN hp.le
  have h1 : N/(N+1) < 1 := (div_lt_one hp).mpr (by linarith)
  have he : (N/(N+1))/(1-N/(N+1)) = N := by
    field_simp
    ring
  rw [thermalSpectralEntropy, (thermalEntropy_hasSum h0 h1).tsum_eq,
    thermalEntropy_eq_bosonic h0 h1, he]

/-- The same Holevo function is a difference of actual thermal spectral entropy
series; no abstract Holevo-function hypothesis appears. -/
theorem holevo_spectral_formula {x y : ℝ} {z : ℂ} (hg : Physical x y z) :
    holevo x y z =
      (thermalSpectralEntropy (occupationFirst (moments x y z)) +
       thermalSpectralEntropy (occupationSecond (moments x y z)) -
       thermalSpectralEntropy (occupationConditional (moments x y z))) / Real.log 2 := by
  obtain ⟨h1,h2,hc⟩ := occupations_nonneg hg
  rw [thermalSpectralEntropy_eq h1, thermalSpectralEntropy_eq h2,
    thermalSpectralEntropy_eq hc]
  exact scalarHolevo_eq_occupations hg

theorem holevo_component_thermal_schur (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : Λ ∈ CVQKD.Resolution.matrixBall) :
    holevo (CVQKD.Components.aliceVariance Λ) (CVQKD.Components.bobVariance Λ)
      (CVQKD.Components.recordedCorrelation Λ) =
      (thermalEntropy (thermalRatio (CVQKD.Components.symplecticFirst Λ)) +
       thermalEntropy (thermalRatio (CVQKD.Components.symplecticSecond Λ)) -
       thermalEntropy (1 - 1 / CVQKD.Components.schurVariance Λ)) / Real.log 2 := by
  rw [holevo_component]
  exact (component_thermalEntropy_difference_schur Λ hΛ).symm

/-- Adding epsilon I changes only the two diagonal moments. -/
theorem regularized_moments (x y : ℝ) (z : ℂ) (ε : ℝ) :
    regularized (moments x y z) ε = moments (x+ε) (y+ε) z := rfl

theorem regularized_physical_interior {x y : ℝ} {z : ℂ} (hg : Physical x y z)
    {ε : ℝ} (hε : 0 < ε) : StrictPhysical (moments (x+ε) (y+ε) z) :=
  regularized_strict hg hε

theorem prescribed_physical_interior {x y : ℝ} {z : ℂ} (hg : Physical x y z)
    {n : ℕ} (hn : 0 < n) :
    StrictPhysical (moments (x+1/Real.sqrt (n : ℝ)) (y+1/Real.sqrt (n : ℝ)) z) :=
  prescribed_reference_strict hg hn

end CVQKD.V035Parallel.Gaussian

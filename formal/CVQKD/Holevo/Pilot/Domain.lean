import CVQKD.Parallel.Probability.Confidence
import CVQKD.Parallel.Probability.ThermalEntropy

/-! An isolated outer relaxation of the UNCHANGED existential six-band region.
No statistical theorem or production definition is replaced. -/
noncomputable section
open scoped ComplexOrder
namespace JointHolevoPilot
open CVQKD.Parallel.Probability CVQKD.Components

def rowMin (lo hi : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![lo 0, lo 1, lo 0 + lo 1 + 2 * lo 2, lo 0 + lo 1 - 2 * hi 2,
    lo 0 + lo 1 - 2 * hi 3, lo 0 + lo 1 + 2 * lo 3]

def rowMax (lo hi : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![hi 0, hi 1, hi 0 + hi 1 + 2 * hi 2, hi 0 + hi 1 - 2 * lo 2,
    hi 0 + hi 1 - 2 * lo 3, hi 0 + hi 1 + 2 * hi 3]

theorem rectangle_rows {lo hi e : Fin 4 → ℝ} (he : e ∈ Set.Icc lo hi)
    (j : Fin 6) : rowMin lo hi j ≤ sixForm j e ∧ sixForm j e ≤ rowMax lo hi j := by
  have h0 := And.intro (he.1 0) (he.2 0)
  have h1 := And.intro (he.1 1) (he.2 1)
  have h2 := And.intro (he.1 2) (he.2 2)
  have h3 := And.intro (he.1 3) (he.2 3)
  fin_cases j <;> dsimp [rowMin, rowMax, sixForm] <;> constructor <;> linarith

def minCorner (lo hi : Fin 4 → ℝ) (j : Fin 6) : Fin 4 → ℝ :=
  fun k => if (j = 3 ∧ k = 2) ∨ (j = 4 ∧ k = 3) then hi k else lo k
def maxCorner (lo hi : Fin 4 → ℝ) (j : Fin 6) : Fin 4 → ℝ :=
  fun k => if (j = 3 ∧ k = 2) ∨ (j = 4 ∧ k = 3) then lo k else hi k

theorem minCorner_mem {lo hi : Fin 4 → ℝ} (h : lo ≤ hi) (j : Fin 6) :
    minCorner lo hi j ∈ Set.Icc lo hi := by
  constructor
  · intro k
    dsimp [minCorner]
    split
    · exact h k
    · exact le_rfl
  · intro k
    dsimp [minCorner]
    split
    · exact le_rfl
    · exact h k

theorem maxCorner_mem {lo hi : Fin 4 → ℝ} (h : lo ≤ hi) (j : Fin 6) :
    maxCorner lo hi j ∈ Set.Icc lo hi := by
  constructor
  · intro k
    dsimp [maxCorner]
    split
    · exact le_rfl
    · exact h k
  · intro k
    dsimp [maxCorner]
    split
    · exact h k
    · exact le_rfl

theorem rowMin_attained (lo hi : Fin 4 → ℝ) (j : Fin 6) :
    sixForm j (minCorner lo hi j) = rowMin lo hi j := by
  fin_cases j <;> dsimp [sixForm, minCorner, rowMin]

theorem rowMax_attained (lo hi : Fin 4 → ℝ) (j : Fin 6) :
    sixForm j (maxCorner lo hi j) = rowMax lo hi j := by
  fin_cases j <;> dsimp [sixForm, maxCorner, rowMax]

theorem physical_six_nonneg {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters)
    (j : Fin 6) : 0 ≤ sixForm j g := by
  rcases hg with ⟨ha, hb, hc⟩
  have hr : 4 * g 2 ^ 2 ≤ (g 0 + g 1) ^ 2 := by
    nlinarith [sq_nonneg (g 0 - g 1), sq_nonneg (g 3),
      abs_nonneg (2 * g 0 - 2 * g 1)]
  have hi : 4 * g 3 ^ 2 ≤ (g 0 + g 1) ^ 2 := by
    nlinarith [sq_nonneg (g 0 - g 1), sq_nonneg (g 2),
      abs_nonneg (2 * g 0 - 2 * g 1)]
  have hr' := abs_le_of_sq_le_sq' (show (2 * g 2) ^ 2 ≤ (g 0 + g 1) ^ 2 by nlinarith)
    (show 0 ≤ g 0 + g 1 by linarith)
  have hi' := abs_le_of_sq_le_sq' (show (2 * g 3) ^ 2 ≤ (g 0 + g 1) ^ 2 by nlinarith)
    (show 0 ≤ g 0 + g 1 by linarith)
  fin_cases j <;> dsimp [sixForm] <;> linarith [hr'.1, hr'.2, hi'.1, hi'.2]

def jointOuter (n : ℕ) (u : ℝ) (lo hi : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {g | g ∈ physicalParameters ∧ ∀ j : Fin 6,
    max 0 (rowMin lo hi j / kappaPlus n u) ≤ sixForm j g ∧
      sixForm j g ≤ rowMax lo hi j / kappaMinus n u}

/-- The single witness is unpacked once, and all six constraints are retained.
This is a containment theorem, not an elimination equivalence. -/
theorem confidence_subset_jointOuter (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hun : u < (n : ℝ) / 2) (lo hi : Fin 4 → ℝ) :
    confidenceSet n u lo hi ⊆ jointOuter n u lo hi := by
  intro g hg
  have hphys := hg.1
  rcases hg with ⟨_, e, he, hb⟩
  have hn : 0 < (n : ℝ) := by linarith
  have hkp : 0 < kappaPlus n u := by
    dsimp [kappaPlus]
    positivity
  refine ⟨hphys, fun j => ?_⟩
  have hrow := rectangle_rows he j
  constructor
  · apply max_le (physical_six_nonneg hphys j)
    apply (div_le_iff₀ hkp).mpr
    simpa only [mul_comm] using hrow.1.trans (hb j).2
  · apply (le_div_iff₀ (kappaMinus_pos n hu hun)).mpr
    simpa only [mul_comm] using (hb j).1.trans hrow.2

def scalarA (g : Fin 4 → ℝ) : ℝ := 2 * g 0 - 1
def scalarB (g : Fin 4 → ℝ) : ℝ := 2 * g 1 - 1
def scalarZ (g : Fin 4 → ℝ) : ℝ := 4 * (g 2 ^ 2 + g 3 ^ 2)
def scalarD (g : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((scalarA g + scalarB g) ^ 2 - 4 * scalarZ g)
def scalarConditional (g : Fin 4 → ℝ) : ℝ :=
  scalarA g - scalarZ g / (scalarB g + 1)
def scalarHolevo (g : Fin 4 → ℝ) : ℝ :=
  covarianceHolevoBits ((scalarD g + |scalarA g - scalarB g|) / 2)
    ((scalarD g - |scalarA g - scalarB g|) / 2) (scalarConditional g)

/-- Exact agreement with the production covariance expression, even before
physicality is assumed. No correlation sign or symplectic ordering is changed. -/
theorem scalarHolevo_component (Λ : CVQKD.Fock.ParameterMatrix) :
    scalarHolevo (componentParameters Λ) = componentCovarianceHolevoBits Λ := by
  have hz : scalarZ (componentParameters Λ) = correlationAmplitude Λ ^ 2 := by
    change 4 * ((recordedCorrelation Λ).re ^ 2 + (recordedCorrelation Λ).im ^ 2) =
      (2 * ‖recordedCorrelation Λ‖) ^ 2
    rw [mul_pow, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  have ha : scalarA (componentParameters Λ) = quantumA Λ := rfl
  have hb : scalarB (componentParameters Λ) = quantumB Λ := rfl
  unfold scalarHolevo scalarD scalarConditional
  rw [hz, ha, hb]
  rfl

/-- The two production symplectic orderings are explicitly interchangeable. -/
theorem scalarHolevo_unsorted (g : Fin 4 → ℝ) :
    scalarHolevo g = covarianceHolevoBits
      ((scalarD g + scalarA g - scalarB g) / 2)
      ((scalarD g - scalarA g + scalarB g) / 2) (scalarConditional g) :=
  (covarianceHolevoBits_sorted _ _ _ _).symm

/-- The joint row product retains a dependence lost in a coordinate box. -/
theorem discriminant_joint_identity (g : Fin 4 → ℝ) :
    (scalarA g + scalarB g) ^ 2 - 4 * scalarZ g =
      4 * ((sixForm 2 g - 1) * (sixForm 3 g - 1) - 4 * g 3 ^ 2) := by
  dsimp [scalarA, scalarB, scalarZ, sixForm]
  ring

end JointHolevoPilot

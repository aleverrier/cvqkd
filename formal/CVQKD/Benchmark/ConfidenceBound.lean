import CVQKD.Benchmark.Parameters
import CVQKD.Benchmark.EntropyBound

/-! A universal rational enclosure of the literal six-statistic confidence
region. All inequalities are checked in Lean; the exploratory arithmetic file
is neither read nor trusted. Complex correlation uncertainty is retained. -/
noncomputable section
open scoped ComplexOrder
namespace CVQKD.Benchmark
open CVQKD.Components CVQKD.Parallel.Probability

def rowWidth (j : Fin 6) : ℝ := if j = 0 ∨ j = 1 then width else 4 * width
def lowerRow (j : Fin 6) : ℝ :=
  (sixForm j centre - rowWidth j) / (1 + 1 / 440 + 1 / 390625)
def upperRow (j : Fin 6) : ℝ :=
  (sixForm j centre + rowWidth j) / (1 - 1 / 440)

theorem rectangle_six_bounds {e : Fin 4 → ℝ} (he : e ∈ rectangle.region) (j : Fin 6) :
    sixForm j centre - rowWidth j ≤ sixForm j e ∧
      sixForm j e ≤ sixForm j centre + rowWidth j := by
  have h0 := And.intro (he.1 0) (he.2 0)
  have h1 := And.intro (he.1 1) (he.2 1)
  have h2 := And.intro (he.1 2) (he.2 2)
  have h3 := And.intro (he.1 3) (he.2 3)
  dsimp [rectangle, centre] at h0 h1 h2 h3
  fin_cases j <;> dsimp [sixForm, centre, rowWidth] <;> constructor <;> linarith

theorem row_lower_pos (j : Fin 6) : 0 < sixForm j centre - rowWidth j := by
  fin_cases j <;> dsimp [sixForm, centre, rowWidth] <;>
    norm_num [variance, correlation, width]

/-- Every original confidence-band witness yields these six rational intervals.
The existential confidence set is not changed. -/
theorem confidence_six_bounds {g : Fin 4 → ℝ}
    (hg : g ∈ confidenceSet modes confidenceU rectangle.lower rectangle.upper) (j : Fin 6) :
    lowerRow j ≤ sixForm j g ∧ sixForm j g ≤ upperRow j := by
  rcases hg with ⟨_hphys, e, he, hb⟩
  have he' : e ∈ rectangle.region := he
  have heB := rectangle_six_bounds he' j
  have hkp : 0 < kappaPlus modes confidenceU := by
    dsimp [kappaPlus]
    have hu : 0 ≤ confidenceU / (modes : ℝ) := by norm_num [confidenceU, modes]
    linarith [Real.sqrt_nonneg (2 * confidenceU / (modes : ℝ))]
  have hgv : 0 < sixForm j g :=
    (mul_pos_iff_of_pos_left hkp).mp
      ((row_lower_pos j).trans_le (heB.1.trans (hb j).2))
  constructor
  · dsimp [lowerRow]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 1 / 440 + 1 / 390625)).mpr
    have h := mul_le_mul_of_nonneg_right kappaPlus_upper hgv.le
    linarith [(hb j).2, heB.1]
  · dsimp [upperRow]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 440)).mpr
    have h := mul_le_mul_of_nonneg_right kappaMinus_lower hgv.le
    linarith [(hb j).1, heB.2]

def outerLower : Fin 4 → ℝ :=
  ![variance - 27 / 4000, variance - 27 / 4000,
    correlation - 31 / 4000, -(31 / 4000)]
def outerUpper : Fin 4 → ℝ :=
  ![variance + 27 / 4000, variance + 27 / 4000,
    correlation + 31 / 4000, 31 / 4000]

/-- Required containment of the actual confidence region in the outer box,
including both signs of the imaginary correlation. -/
theorem confidenceSet_subset_outer :
    confidenceSet modes confidenceU rectangle.lower rectangle.upper ⊆
      Set.Icc outerLower outerUpper := by
  intro g hg
  have h0 := confidence_six_bounds hg 0
  have h1 := confidence_six_bounds hg 1
  have h2 := confidence_six_bounds hg 2
  have h3 := confidence_six_bounds hg 3
  have h4 := confidence_six_bounds hg 4
  have h5 := confidence_six_bounds hg 5
  dsimp [lowerRow, upperRow, sixForm, centre, rowWidth] at h0 h1 h2 h3 h4 h5
  norm_num [lowerRow, upperRow, sixForm, centre, variance, correlation, rowWidth, width]
    at h0 h1 h2 h3 h4 h5
  have ha : variance - 27 / 4000 ≤ g 0 ∧ g 0 ≤ variance + 27 / 4000 := by
    norm_num [variance]
    constructor <;> linarith
  have hb : variance - 27 / 4000 ≤ g 1 ∧ g 1 ≤ variance + 27 / 4000 := by
    norm_num [variance]
    constructor <;> linarith
  have hc : correlation - 31 / 4000 ≤ g 2 ∧ g 2 ≤ correlation + 31 / 4000 := by
    norm_num [correlation]
    constructor <;> linarith
  have hi : -(31 / 4000) ≤ g 3 ∧ g 3 ≤ 31 / 4000 := by
    constructor <;> norm_num <;> linarith
  constructor
  · intro j
    fin_cases j
    · exact ha.1
    · exact hb.1
    · exact hc.1
    · exact hi.1
  · intro j
    fin_cases j
    · exact ha.2
    · exact hb.2
    · exact hc.2
    · exact hi.2

/-- Rational covariance algebra controls both actual unsorted symplectic
expressions. The negative imaginary-correlation term is dropped by its sign. -/
theorem confidence_symplectic_bounds (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hg : componentParameters Λ ∈
      confidenceSet modes confidenceU rectangle.lower rectangle.upper) :
    symplecticFirst Λ ≤ 9 / 8 ∧
      symplecticSecond Λ ≤ 9 / 8 := by
  have hb := confidenceSet_subset_outer hg
  have hA := And.intro (hb.1 0) (hb.2 0)
  have hB := And.intro (hb.1 1) (hb.2 1)
  have hC := hb.1 2
  dsimp [componentParameters, outerLower, outerUpper] at hA hB hC
  have ha := quantumA_one_le Λ hΛ
  have hb' := quantumB_one_le Λ hΛ
  have hsum : quantumA Λ + quantumB Λ ≤ 4 * (variance + 27 / 4000) - 2 := by
    dsimp [quantumA, quantumB]
    linarith
  have hsum0 : 0 ≤ quantumA Λ + quantumB Λ := by linarith
  have hsq := (sq_le_sq₀ hsum0 (by norm_num [variance] :
    (0 : ℝ) ≤ 4 * (variance + 27 / 4000) - 2)).mpr hsum
  have hcr : (correlation - 31 / 4000) ^ 2 ≤ (recordedCorrelation Λ).re ^ 2 := by
    have hpos : 0 ≤ correlation - 31 / 4000 := by norm_num [correlation]
    exact (sq_le_sq₀ hpos (hpos.trans hC)).mpr hC
  have hc : 16 * (correlation - 31 / 4000) ^ 2 ≤ 4 * correlationAmplitude Λ ^ 2 := by
    dsimp [correlationAmplitude]
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (recordedCorrelation Λ).im]
  have hd : spectralDiscriminant Λ ≤ 9 / 4 - 27 / 1000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · have hr : (4 * (variance + 27 / 4000) - 2) ^ 2 -
          16 * (correlation - 31 / 4000) ^ 2 ≤ (9 / 4 - 27 / 1000 : ℝ) ^ 2 := by
        norm_num [variance, correlation]
      linarith
  have hab : quantumA Λ - quantumB Λ ≤ 27 / 1000 := by
    dsimp [quantumA, quantumB]
    norm_num at hA hB ⊢
    linarith
  have hba : quantumB Λ - quantumA Λ ≤ 27 / 1000 := by
    dsimp [quantumA, quantumB]
    norm_num at hA hB ⊢
    linarith
  dsimp [symplecticFirst, symplecticSecond]
  constructor <;> linarith

/-- Literal hchi required by pm_cptp_native_protocol_joint_key_abort for the
fixed finite rectangle, n and u. No optimisation, analytic or sampling premise. -/
theorem confidence_holevo (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hg : componentParameters Λ ∈
      confidenceSet modes confidenceU rectangle.lower rectangle.upper) :
    componentCovarianceHolevoBits Λ ≤ chiBar := by
  have h := confidence_symplectic_bounds Λ hΛ hg
  exact componentHolevo_le_three_quarters Λ hΛ h.1 h.2

end CVQKD.Benchmark

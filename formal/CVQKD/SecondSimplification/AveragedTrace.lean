import CVQKD.Parallel.ClippingAssembly.Loss
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! The sharp homogeneous trace estimate for two positive contractions when
the second one commutes with the input state.  Square-root columns provide
the trace pairing; no positivity of an arbitrary product is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  CVQKD.Parallel.ClippingAssembly ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hermitian cross term `F R + R F*`, constructed by real polarization.
All three terms are actual trace-class sandwiches. -/
def selfCross (F : H →L[ℂ] H) (R : HermitianTC H) : HermitianTC H :=
  sandwichMap (1 + F) R - R - sandwichMap F R

theorem selfCross_operator (F : H →L[ℂ] H) (R : HermitianTC H) :
    operator (selfCross F R) = F * operator R + operator R * F.adjoint := by
  change (1 + F) * (operator R * (1 + F).adjoint) - operator R -
    F * (operator R * F.adjoint) = _
  rw [map_add, adjoint_one]
  noncomm_ring

theorem selfCross_sub (F : H →L[ℂ] H) (R S : HermitianTC H) :
    selfCross F (R - S) = selfCross F R - selfCross F S := by
  simp only [selfCross, map_sub]
  abel

/-- Absolute convergence and exact trace pairing from positive square-root
columns.  This is valid without a trace-class hypothesis on the filter. -/
theorem selfCross_trace_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (F : H →L[ℂ] H) {R : HermitianTC H} (hR : Positive R) :
    HasSum (fun i => 2 * (inner ℂ (CFC.sqrt (operator R) (b i))
      (F (CFC.sqrt (operator R) (b i)))).re) (realTrace (selfCross F R)) := by
  have h := ((positive_hasSum_sandwich_trace b hR (1 + F)).sub
    (positive_hasSum_sqrt_columns b hR)).sub (positive_hasSum_sandwich_trace b hR F)
  simp only [selfCross, map_sub]
  apply h.congr_fun
  intro i
  simp only [add_apply, one_def, id_apply]
  rw [norm_add_sq (𝕜 := ℂ)]
  ring_nf
  rfl

/-- A positive bounded filter has a nonnegative real trace pairing with a
positive trace-class state.  The Hermitian cross operator need not be positive. -/
theorem selfCross_trace_nonneg (F : H →L[ℂ] H) (hF : 0 ≤ F)
    {R : HermitianTC H} (hR : Positive R) :
    0 ≤ realTrace (selfCross F R) := by
  rw [← (selfCross_trace_hasSum (chosenBasis H) F hR).tsum_eq]
  apply tsum_nonneg
  intro i
  exact mul_nonneg (by norm_num)
    (((nonneg_iff_isPositive F).mp hF).re_inner_nonneg_right _)

/-- The second trace-pairing comparison is precisely `F squared <= F`. -/
theorem selfCross_trace_ge_twice_sandwich (F : H →L[ℂ] H)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) {R : HermitianTC H} (hR : Positive R) :
    2 * realTrace (sandwichMap F R) ≤ realTrace (selfCross F R) := by
  have hF := (nonneg_iff_isPositive F).mp hF0
  have hs : F ^ 2 ≤ F := by
    simpa using CStarAlgebra.pow_antitone hF0 hF1 (show 1 ≤ 2 by decide)
  have hp := (nonneg_iff_isPositive _).mp (sub_nonneg.mpr hs)
  apply hasSum_le _ ((positive_hasSum_sandwich_trace (chosenBasis H) hR F).mul_left 2)
    (selfCross_trace_hasSum (chosenBasis H) F hR)
  intro i
  have hi := hp.re_inner_nonneg_right (CFC.sqrt (operator R) (chosenBasis H i))
  change 0 ≤ (inner ℂ _ ((F - F ^ 2) _)).re at hi
  simp only [sub_apply, inner_sub_right, Complex.sub_re,
    ← norm_sq_apply_selfAdjoint F hF.isSymmetric.clm_adjoint_eq] at hi
  linarith

/-- A commuting positive bounded/trace-class product is genuinely positive
and trace class, by the existing two-sided ideal and positive-cone saturation. -/
def commutingLeftProduct (G : H →L[ℂ] H) (R : HermitianTC H)
    (hG : 0 ≤ G) (hR : Positive R) (hGR : Commute G (operator R)) : HermitianTC H :=
  ofPositive ⟨G * operator R, by
    change G ∘L operator R ∈ operators H
    simpa only [one_def, adjoint_id, comp_id] using
      cross_mem G (1 : H →L[ℂ] H) (operator_mem R)⟩
    ((nonneg_iff_isPositive _).mp
      (Commute.mul_nonneg hG ((nonneg_iff_isPositive _).mpr hR) hGR))

theorem commutingLeftProduct_operator (G : H →L[ℂ] H) (R : HermitianTC H)
    (hG : 0 ≤ G) (hR : Positive R) (hGR : Commute G (operator R)) :
    operator (commutingLeftProduct G R hG hR hGR) = G * operator R := rfl

theorem commutingLeftProduct_sub_sandwich_positive (G : H →L[ℂ] H)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1) {R : HermitianTC H} (hR : Positive R)
    (hGR : Commute G (operator R)) :
    Positive (commutingLeftProduct G R hG0 hR hGR - sandwichMap G R) := by
  have hs : G ^ 2 ≤ G := by
    simpa using CStarAlgebra.pow_antitone hG0 hG1 (show 1 ≤ 2 by decide)
  have hGa := ((nonneg_iff_isPositive _).mp hG0).isSymmetric.clm_adjoint_eq
  have hp := Commute.mul_nonneg (sub_nonneg.mpr hs)
    ((nonneg_iff_isPositive _).mpr hR) (hGR.sub_left (hGR.pow_left 2))
  change (G * operator R - G * (operator R * G.adjoint)).IsPositive
  rw [hGa, hGR.symm.eq, ← mul_assoc, ← pow_two, ← sub_mul]
  exact (nonneg_iff_isPositive _).mp hp

end CVQKD.SecondSimplification

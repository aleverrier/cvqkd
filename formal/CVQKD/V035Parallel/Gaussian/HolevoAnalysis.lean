import CVQKD.HolevoScore.MajorantGradient
import CVQKD.HolevoScore.CovarianceMatrix
import CVQKD.HolevoScore.Regularization
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# v0.35: concavity and the constructed global affine Holevo bound

The unchanged physical function and complex covariance convention are imported.
This leaf adds full-domain concavity, boundary continuity, and the strictly positive
Bob diagonal needed to normalize the score. All analytic ingredients are proved;
there are no assumed concavity, entropy-integral or Gaussian-Holevo premises.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ComplexOrder
namespace CVQKD.V035Parallel.Gaussian
open CVQKD.HolevoScore CVQKD.Parallel.Probability JointHolevoPilot

/-- Covariance is linear in all four real coordinates, including the imaginary
correlation. -/
theorem covarianceMatrix_combo (g h : Fin 4 → ℝ) (a b : ℝ) :
    covarianceMatrix (a • g + b • h) = a • covarianceMatrix g + b • covarianceMatrix h := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals simp [covarianceMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  all_goals ring

/-- Both vacuum-defect matrices remain positive under convex mixing. -/
theorem convex_physicalParameters : Convex ℝ physicalParameters := by
  intro g hg h hh a b ha hb hab
  have hp := (physical_iff_covarianceMatrix_vacuum_psd g).mp hg
  have hq := (physical_iff_covarianceMatrix_vacuum_psd h).mp hh
  have he (C : Matrix (Fin 2) (Fin 2) ℂ) :
      covarianceMatrix (a • g + b • h) - C =
        a • (covarianceMatrix g - C) + b • (covarianceMatrix h - C) := by
    rw [covarianceMatrix_combo, smul_sub, smul_sub]
    have hc : a • C + b • C = C := by rw [← add_smul, hab, one_smul]
    calc
      _ = a • covarianceMatrix g + b • covarianceMatrix h - (a • C + b • C) := by rw [hc]
      _ = _ := by abel
  apply (physical_iff_covarianceMatrix_vacuum_psd _).mpr
  constructor
  · rw [he]
    exact (hp.1.smul ha).add (hq.1.smul hb)
  · rw [he]
    exact (hp.2.smul ha).add (hq.2.smul hb)

/-- At an open integration parameter the reference may itself be on the
physical boundary. This stronger local support is useful for concavity. -/
theorem physical_referenceWeight_nonneg {s : Fin 4 → ℝ}
    (hs : s ∈ physicalParameters) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    0 ≤ referenceWeight s θ := by
  have ht := physical_schur_gt hs hθ
  have ht0 : 0 < schur (s 0) (s 1) (s 2) (s 3) θ := by linarith [hθ.2]
  exact div_nonneg (by linarith [hθ.2]) (mul_pos ht0 (sub_pos.mpr ht)).le

theorem holevoIntegrand_le_physical_reference {s g : Fin 4 → ℝ}
    (hs : s ∈ physicalParameters) (hg : g ∈ physicalParameters)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    holevoIntegrand g θ ≤ holevoIntegrand s θ +
      referenceWeight s θ * referenceDirection s g θ := by
  have hlog := logRatio_le_tangent (by linarith [hθ.2] : 0 ≤ 1-θ)
    (physical_schur_gt hs hθ) (physical_schur_gt hg hθ)
  have hschur := schur_le_tangent (s 0) (s 1) (s 2) (s 3)
    (g 0) (g 1) (g 2) (g 3) θ
    (by linarith [hg.1,hθ.2]) (by linarith [hs.1,hθ.2])
  have hd : schur (g 0) (g 1) (g 2) (g 3) θ -
      schur (s 0) (s 1) (s 2) (s 3) θ ≤ referenceDirection s g θ := by
    dsimp [schurTangent,referenceDirection,corrSq] at *
    linarith
  have hm := mul_le_mul_of_nonneg_left hd (physical_referenceWeight_nonneg hs hθ)
  rw [holevoIntegrand_eq_logRatio hg hθ,holevoIntegrand_eq_logRatio hs hθ]
  change _ ≤ _ + referenceWeight s θ * _ at hlog
  linarith

/-- Cancellation of the directional terms at a convex barycentre. -/
theorem referenceDirection_combo_zero (g h : Fin 4 → ℝ) (a b θ : ℝ)
    (hab : a+b=1) :
    a * referenceDirection (a • g + b • h) g θ +
      b * referenceDirection (a • g + b • h) h θ = 0 := by
  have hcoord (j : Fin 4) :
      a*(g j-(a*g j+b*h j))+b*(h j-(a*g j+b*h j))=0 := by
    calc
      _ = (1-(a+b))*(a*g j+b*h j) := by ring
      _ = 0 := by rw [hab]; ring
  dsimp [referenceDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hcoord 1 +
    corrSq (a • g+b • h)/(a*g 0+b*h 0-θ)^2 * hcoord 0 -
    2*(a*g 2+b*h 2)/(a*g 0+b*h 0-θ)*hcoord 2 -
    2*(a*g 3+b*h 3)/(a*g 0+b*h 0-θ)*hcoord 3

/-- The actual logarithmic integrand is concave even at boundary moments. -/
theorem concaveOn_holevoIntegrand {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ConcaveOn ℝ physicalParameters (fun g => holevoIntegrand g θ) := by
  refine ⟨convex_physicalParameters, ?_⟩
  intro g hg h hh a b ha hb hab
  have hm := convex_physicalParameters hg hh ha hb hab
  have hg' := mul_le_mul_of_nonneg_left (holevoIntegrand_le_physical_reference hm hg hθ) ha
  have hh' := mul_le_mul_of_nonneg_left (holevoIntegrand_le_physical_reference hm hh hθ) hb
  have hz := referenceDirection_combo_zero g h a b θ hab
  have hc : a * (holevoIntegrand (a • g+b • h) θ +
      referenceWeight (a • g+b • h) θ * referenceDirection (a • g+b • h) g θ) +
      b * (holevoIntegrand (a • g+b • h) θ +
      referenceWeight (a • g+b • h) θ * referenceDirection (a • g+b • h) h θ) =
      holevoIntegrand (a • g+b • h) θ := by
    calc
      _ = (a+b)*holevoIntegrand (a • g+b • h) θ +
        referenceWeight (a • g+b • h) θ *
          (a*referenceDirection (a • g+b • h) g θ+
           b*referenceDirection (a • g+b • h) h θ) := by ring
      _ = _ := by rw [hab,hz]; ring
  simpa only [smul_eq_mul] using (add_le_add hg' hh').trans hc.le

/-- Full physical-domain concavity of the unchanged Holevo function in bits.
No strictly physical input and no real-correlation restriction is imposed. -/
theorem concaveOn_scalarHolevo : ConcaveOn ℝ physicalParameters scalarHolevo := by
  refine ⟨convex_physicalParameters, ?_⟩
  intro g hg h hh a b ha hb hab
  have hm := convex_physicalParameters hg hh ha hb hab
  have hi := setIntegral_mono_on
    (((integrableOn_holevoIntegrand hg).const_mul a).add
      ((integrableOn_holevoIntegrand hh).const_mul b))
    (integrableOn_holevoIntegrand hm) measurableSet_Ioo
    (fun θ hθ => (concaveOn_holevoIntegrand hθ).2 hg hh ha hb hab)
  simp only [Pi.add_apply] at hi
  rw [integral_add ((integrableOn_holevoIntegrand hg).const_mul a)
    ((integrableOn_holevoIntegrand hh).const_mul b), integral_const_mul, integral_const_mul] at hi
  have hl := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
    (show g 1 ∈ Ioi (0:ℝ) by change 0 < g 1; linarith [hg.2.1])
    (show h 1 ∈ Ioi (0:ℝ) by change 0 < h 1; linarith [hh.2.1]) ha hb hab
  simp only [smul_eq_mul] at hl
  have hnum : a*(1+Real.log (g 1)+∫ θ in Ioo (0:ℝ) 1, holevoIntegrand g θ)+
      b*(1+Real.log (h 1)+∫ θ in Ioo (0:ℝ) 1, holevoIntegrand h θ) ≤
      1+Real.log ((a • g+b • h) 1)+
        ∫ θ in Ioo (0:ℝ) 1, holevoIntegrand (a • g+b • h) θ := by
    dsimp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    nlinarith
  rw [scalarHolevo_integral hg, scalarHolevo_integral hh, scalarHolevo_integral hm]
  simp only [smul_eq_mul]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hnum (Real.log_pos (by norm_num : (1:ℝ)<2)).le

/-- Entropy continuity includes zero occupation. Only the physically guaranteed
positive Bob variance is needed for the conditional occupation. -/
theorem continuousOn_scalarHolevo : ContinuousOn scalarHolevo physicalParameters := by
  have hD : Continuous discriminant := by unfold discriminant corrSq; fun_prop
  have h1 : Continuous occupationFirst := by unfold occupationFirst; fun_prop
  have h2 : Continuous occupationSecond := by unfold occupationSecond; fun_prop
  have hc : ContinuousOn occupationConditional physicalParameters := by
    unfold occupationConditional determinant corrSq
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro g hg
    linarith [hg.2.1]
  have h := (((continuous_bosonicEntropy.comp h1).continuousOn.add
    (continuous_bosonicEntropy.comp h2).continuousOn).sub
    (continuous_bosonicEntropy.comp_continuousOn hc)).div_const
      (Real.log 2)
  exact h.congr (fun g hg => scalarHolevo_eq_occupations hg)

/-- Integral identity at every physical moment, including pure/vacuum boundary
points, in exactly the manuscript's thermal entropy and bits convention. -/
theorem holevo_integral_full_domain {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    scalarHolevo g = (1 + Real.log (g 1) +
      ∫ θ in Ioo (0 : ℝ) 1, holevoIntegrand g θ) / Real.log 2 :=
  scalarHolevo_integral hg

/-- Quantitative Bob diagonal; this is stronger than nonzero total trace. -/
theorem referenceScore_bob_lower {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    1 / (s 1 * Real.log 2) ≤ (referenceScore s).mB := by
  have hi : 0 ≤ ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 1 θ := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with θ hθ
    exact referenceWeight_nonneg hs ⟨hθ.1.le,hθ.2.le⟩
  change _ ≤ (1/s 1 + ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 1 θ)/Real.log 2
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num : (1:ℝ)<2)).le

theorem explicitGradient_bob_lower {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    1 / (s 1 * Real.log 2) ≤ (explicitGradient s).mB := by
  rw [← referenceScore_eq_explicitGradient hs]
  exact referenceScore_bob_lower hs

theorem explicitGradient_bob_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < (explicitGradient s).mB := by
  have hp : 0 < 1 / (s 1 * Real.log 2) :=
    one_div_pos.mpr (mul_pos (by linarith [hs.2.1]) (Real.log_pos (by norm_num)))
  exact hp.trans_le (explicitGradient_bob_lower hs)

/-- The exact complex coefficient matrix of the entropy gradient is PSD;
its off diagonal retains both real and imaginary derivatives. -/
theorem explicitGradient_matrix_posSemidef {s : Fin 4 → ℝ}
    (hs : StrictPhysical s) : (explicitGradient s).matrix.PosSemidef :=
  ((explicitGradient s).psd_iff_matrix_posSemidef).mp (explicitGradient_psd hs)

/-- Boundary-valid affine tangent stated as the manuscript's matrix trace.
The entropy derivative and all analytic support inequalities have been proved in
the imported closure; no affine-majorant certificate is assumed. -/
theorem matrix_global_affine_holevo {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ explicitIntercept s +
      ((explicitGradient s).matrix * covarianceMatrix g).trace.re := by
  rw [Score.real_trace_matrix_mul_covariance]
  exact explicit_global_affine_majorant hs hg

/-- All entries of the tangent matrix are the integrated coefficients of
Appendix 09, with the 1/y Bob term and the division by ln 2 retained. -/
theorem explicitGradient_integral_coefficients {s : Fin 4 → ℝ}
    (hs : StrictPhysical s) :
    (explicitGradient s).mA =
      (∫ θ in Ioo (0:ℝ) 1, referenceCoefficient s 0 θ) / Real.log 2 ∧
    (explicitGradient s).mB =
      (1/s 1 + ∫ θ in Ioo (0:ℝ) 1, referenceCoefficient s 1 θ) / Real.log 2 ∧
    (explicitGradient s).qR =
      (∫ θ in Ioo (0:ℝ) 1, referenceCoefficient s 2 θ) / Real.log 2 ∧
    (explicitGradient s).qI =
      (∫ θ in Ioo (0:ℝ) 1, referenceCoefficient s 3 θ) / Real.log 2 := by
  rw [← referenceScore_eq_explicitGradient hs]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The nats coefficient matrix under the integral. -/
def tangentIntegrandScore (s : Fin 4 → ℝ) (θ : ℝ) : Score where
  mA := referenceCoefficient s 0 θ
  mB := referenceCoefficient s 1 θ
  qR := referenceCoefficient s 2 θ
  qI := referenceCoefficient s 3 θ

/-- The vector whose outer product is the manuscript's rank-one matrix,
with arbitrary imaginary correlation retained. -/
def tangentRankOneVector (s : Fin 4 → ℝ) (θ : ℝ) : Fin 2 → ℂ :=
  ![⟨-s 2/(s 0-θ),-s 3/(s 0-θ)⟩,1]

/-- Exact factorization of the tangent-integrand matrix as a nonnegative
scalar times v v†; this is an equality of actual complex matrices. -/
theorem tangentIntegrandMatrix_eq_rankOne (s : Fin 4 → ℝ) (θ : ℝ) :
    (tangentIntegrandScore s θ).matrix = referenceWeight s θ •
      Matrix.vecMulVec (tangentRankOneVector s θ) (star (tangentRankOneVector s θ)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals simp (config := {failIfUnchanged := false})
    [tangentIntegrandScore,Score.matrix,covarianceMatrix,tangentRankOneVector,
      Matrix.vecMulVec,Complex.mul_re,Complex.mul_im]
  all_goals simp (config := {failIfUnchanged := false}) only
    [referenceCoefficient,corrSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  all_goals simp (config := {failIfUnchanged := false}) [div_eq_mul_inv,← inv_pow]
  all_goals ring_nf
  all_goals simp

/-- Pointwise matrix positivity needs only a physical reference and an open
integration parameter, not strict physicality. -/
theorem tangentIntegrandMatrix_posSemidef {s : Fin 4 → ℝ}
    (hs : s ∈ physicalParameters) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    (tangentIntegrandScore s θ).matrix.PosSemidef := by
  rw [tangentIntegrandMatrix_eq_rankOne]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul
    (physical_referenceWeight_nonneg hs hθ)

end CVQKD.V035Parallel.Gaussian

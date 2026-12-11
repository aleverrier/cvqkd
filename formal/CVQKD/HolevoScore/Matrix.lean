import CVQKD.HolevoScore.Majorant

/-! Actual coefficients of the constructed affine Holevo witness, in bits.
The positive quadratic-form proof establishes the scalar Hermitian PSD criterion;
it does not infer matrix domination from entrywise rounding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

def referenceCoefficient (s : Fin 4 → ℝ) (j : Fin 4) (θ : ℝ) : ℝ :=
  ![referenceWeight s θ * corrSq s / (s 0-θ)^2,
    referenceWeight s θ,
    -2*referenceWeight s θ*s 2/(s 0-θ),
    -2*referenceWeight s θ*s 3/(s 0-θ)] j

def natsReferenceScore (s : Fin 4 → ℝ) : Score where
  mA := ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 0 θ
  mB := 1/s 1 + ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 1 θ
  qR := ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 2 θ
  qI := ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 3 θ

def referenceScore (s : Fin 4 → ℝ) : Score where
  mA := (natsReferenceScore s).mA / Real.log 2
  mB := (natsReferenceScore s).mB / Real.log 2
  qR := (natsReferenceScore s).qR / Real.log 2
  qI := (natsReferenceScore s).qI / Real.log 2

def referenceIntercept (s : Fin 4 → ℝ) : ℝ := scalarHolevo s - (referenceScore s).value s

theorem continuousOn_referenceCoefficient {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (j : Fin 4) : ContinuousOn (referenceCoefficient s j) (Icc 0 1) := by
  have hc := continuousOn_referenceWeight hs
  have hw : ∀ θ ∈ Icc (0 : ℝ) 1, s 0-θ ≠ 0 := fun θ hθ => by linarith [hs.1,hθ.2]
  fin_cases j
  · exact (hc.mul continuousOn_const).div (by fun_prop) (fun θ hθ => pow_ne_zero 2 (hw θ hθ))
  · exact hc
  · exact ((continuousOn_const.mul hc).mul continuousOn_const).div (by fun_prop) hw
  · exact ((continuousOn_const.mul hc).mul continuousOn_const).div (by fun_prop) hw

theorem integrableOn_referenceCoefficient {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (j : Fin 4) : IntegrableOn (referenceCoefficient s j) (Ioo 0 1) :=
  (continuousOn_referenceCoefficient hs j).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem referenceDirection_expansion (s g : Fin 4 → ℝ) (θ : ℝ) :
    referenceWeight s θ * referenceDirection s g θ =
      referenceCoefficient s 0 θ*(g 0-s 0)+referenceCoefficient s 1 θ*(g 1-s 1)+
      referenceCoefficient s 2 θ*(g 2-s 2)+referenceCoefficient s 3 θ*(g 3-s 3) := by
  dsimp [referenceDirection,referenceCoefficient]
  ring

theorem integral_referenceDirection {s : Fin 4 → ℝ} (hs : StrictPhysical s) (g : Fin 4 → ℝ) :
    ((g 1-s 1)/s 1 + ∫ θ in Ioo (0 : ℝ) 1, referenceWeight s θ * referenceDirection s g θ) =
      (natsReferenceScore s).value g - (natsReferenceScore s).value s := by
  have hf (j : Fin 4) := (integrableOn_referenceCoefficient hs j).mul_const (g j-s j)
  have he : (∫ θ in Ioo (0 : ℝ) 1, referenceWeight s θ * referenceDirection s g θ) =
      ∫ θ in Ioo (0 : ℝ) 1,
        referenceCoefficient s 0 θ*(g 0-s 0)+referenceCoefficient s 1 θ*(g 1-s 1)+
        referenceCoefficient s 2 θ*(g 2-s 2)+referenceCoefficient s 3 θ*(g 3-s 3) :=
    integral_congr_ae (Filter.Eventually.of_forall (referenceDirection_expansion s g))
  have h3 := integral_add (((hf 0).add (hf 1)).add (hf 2)) (hf 3)
  have h2 := integral_add ((hf 0).add (hf 1)) (hf 2)
  have h1 := integral_add (hf 0) (hf 1)
  simp only [Pi.add_apply] at h3 h2 h1
  rw [he,h3,h2,h1]
  simp only [integral_mul_const]
  dsimp [natsReferenceScore,Score.value]
  ring

theorem referenceScore_value (s g : Fin 4 → ℝ) :
    (referenceScore s).value g = (natsReferenceScore s).value g / Real.log 2 := by
  dsimp [referenceScore,Score.value]
  ring

/-- A proved global affine certificate, constructed from a strictly interior
reference and covering the entire unchanged physical comparison family. -/
theorem global_affine_majorant {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ referenceIntercept s + (referenceScore s).value g := by
  have h := scalarHolevo_le_integrated_reference hs hg
  rw [integral_referenceDirection hs g,sub_div] at h
  dsimp [referenceIntercept]
  rw [referenceScore_value,referenceScore_value]
  linarith

theorem reference_majorant_eq (s : Fin 4 → ℝ) :
    referenceIntercept s + (referenceScore s).value s = scalarHolevo s := by
  dsimp [referenceIntercept]
  ring

theorem natsReferenceScore_bob_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < (natsReferenceScore s).mB := by
  have hi : 0 ≤ ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 1 θ := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with θ hθ
    exact referenceWeight_nonneg hs ⟨hθ.1.le,hθ.2.le⟩
  have hy : 0 < s 1 := by linarith [hs.2.1]
  exact add_pos_of_pos_of_nonneg (one_div_pos.mpr hy) hi

theorem referenceCoefficient_quadratic (s : Fin 4 → ℝ) (θ a b c : ℝ) :
    referenceCoefficient s 0 θ*a^2+referenceCoefficient s 1 θ*(b^2+c^2)+
      referenceCoefficient s 2 θ*a*b+referenceCoefficient s 3 θ*a*c =
    referenceWeight s θ*((s 2/(s 0-θ)*a-b)^2+(s 3/(s 0-θ)*a-c)^2) := by
  dsimp [referenceCoefficient,corrSq]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem natsReferenceScore_quadratic_nonneg {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (a b c : ℝ) :
    0 ≤ (natsReferenceScore s).mA*a^2+(natsReferenceScore s).mB*(b^2+c^2)+
      (natsReferenceScore s).qR*a*b+(natsReferenceScore s).qI*a*c := by
  have hf (j : Fin 4) := integrableOn_referenceCoefficient hs j
  have h0 := (hf 0).mul_const (a^2)
  have h1 := (hf 1).mul_const (b^2+c^2)
  have h2 := ((hf 2).mul_const a).mul_const b
  have h3 := ((hf 3).mul_const a).mul_const c
  have he3 := integral_add ((h0.add h1).add h2) h3
  have he2 := integral_add (h0.add h1) h2
  have he1 := integral_add h0 h1
  simp only [Pi.add_apply,integral_mul_const] at he3 he2 he1
  have hi : 0 ≤ ∫ θ in Ioo (0 : ℝ) 1,
      referenceCoefficient s 0 θ*a^2+referenceCoefficient s 1 θ*(b^2+c^2)+
      referenceCoefficient s 2 θ*a*b+referenceCoefficient s 3 θ*a*c := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with θ hθ
    rw [referenceCoefficient_quadratic]
    exact mul_nonneg (referenceWeight_nonneg hs ⟨hθ.1.le,hθ.2.le⟩)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [he3,he2,he1] at hi
  have hy : 0 ≤ 1/s 1*(b^2+c^2) :=
    mul_nonneg (one_div_nonneg.mpr (by linarith [hs.2.1]))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  dsimp [natsReferenceScore]
  nlinarith only [hi,hy]

theorem natsReferenceScore_psd {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    (natsReferenceScore s).psd := by
  have hA := natsReferenceScore_quadratic_nonneg hs 1 0 0
  have hB := natsReferenceScore_bob_pos hs
  simp only [one_pow,zero_pow (by norm_num : 2 ≠ 0),mul_one,mul_zero,add_zero] at hA
  refine ⟨hA,hB.le,?_⟩
  have hq := natsReferenceScore_quadratic_nonneg hs
    (2*(natsReferenceScore s).mB) (-(natsReferenceScore s).qR) (-(natsReferenceScore s).qI)
  have hm : 0 ≤ (natsReferenceScore s).mB *
      (4*(natsReferenceScore s).mA*(natsReferenceScore s).mB-
        ((natsReferenceScore s).qR^2+(natsReferenceScore s).qI^2)) := by
    nlinarith only [hq]
  have := nonneg_of_mul_nonneg_right hm hB
  linarith

theorem referenceScore_psd {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    (referenceScore s).psd := by
  have h := natsReferenceScore_psd hs
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨div_nonneg h.1 hlog.le,div_nonneg h.2.1 hlog.le,?_⟩
  dsimp [referenceScore]
  have he : ((natsReferenceScore s).qR/Real.log 2)^2+((natsReferenceScore s).qI/Real.log 2)^2 =
      ((natsReferenceScore s).qR^2+(natsReferenceScore s).qI^2)/(Real.log 2)^2 := by rw [div_pow,div_pow,add_div]
  rw [he]
  calc
    _ ≤ (4*(natsReferenceScore s).mA*(natsReferenceScore s).mB)/(Real.log 2)^2 :=
      div_le_div_of_nonneg_right h.2.2 (sq_nonneg (Real.log 2))
    _ = _ := by
      simp only [div_eq_mul_inv,←inv_pow]
      ring

theorem referenceScore_nonzero {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < (referenceScore s).mA+(referenceScore s).mB := by
  have hA := (referenceScore_psd hs).1
  have hB : 0 < (referenceScore s).mB :=
    div_pos (natsReferenceScore_bob_pos hs) (Real.log_pos (by norm_num))
  linarith

end CVQKD.HolevoScore

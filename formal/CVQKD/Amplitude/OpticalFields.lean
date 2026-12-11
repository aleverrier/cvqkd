import CVQKD.Amplitude.Lifting
import CVQKD.Components.RetainedDensity

/-! Literal phase-aligned heterodyne amplitudes with ordinary-volume
normalisation. Vector measurability is established before density identities
are used to obtain square integrability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Heterodyne
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Components CVQKD.Resolution
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [MeasurableSpace X] {μ : Measure X}

theorem rankOne_smul_real (r : ℝ) (v : E) :
    rankOneHermitian (r • v) = r ^ 2 • rankOneHermitian v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), rankOneHermitian_smul_complex]
  change ‖(r : ℂ)‖ ^ 2 • rankOneHermitian v = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

def heterodyneAmplitude (n : ℕ) (ψ : EveSpace (Occupation (ABModes n)) E)
    (z : Records n) : E :=
  ((Real.pi ^ n)⁻¹ : ℝ) • eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ

def acceptedAmplitude (n : ℕ) (A : Set (Records n))
    (ψ : EveSpace (Occupation (ABModes n)) E) : Records n → E :=
  A.indicator (heterodyneAmplitude n ψ)

theorem heterodyneAmplitude_density (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) (z : Records n) :
    rankOneHermitian (heterodyneAmplitude n ψ z) = rawDensity n (rankOneHermitian ψ) z := by
  rw [heterodyneAmplitude, rankOne_smul_real, rawDensity, sandwichMap_rankOneHermitian]
  congr 1
  rw [← inv_pow, ← pow_mul, Nat.mul_comm n 2, inv_pow]

theorem acceptedAmplitude_density (n : ℕ) (A : Set (Records n))
    (ψ : EveSpace (Occupation (ABModes n)) E) (z : Records n) :
    rankOneHermitian (acceptedAmplitude n A ψ z) = acceptedDensity n A (rankOneHermitian ψ) z := by
  by_cases hz : z ∈ A
  · simp only [acceptedAmplitude, acceptedDensity, Set.indicator_of_mem hz,
      heterodyneAmplitude_density]
  · simp only [acceptedAmplitude, acceptedDensity, Set.indicator_of_notMem hz]
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem continuous_heterodyneAmplitude (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) : Continuous (heterodyneAmplitude n ψ) :=
  ((continuous_opticalBra_apply ψ).comp (continuous_recordAmplitude n)).const_smul _

theorem acceptedAmplitude_measurable_joint (n : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) {ψ : X → EveSpace (Occupation (ABModes n)) E}
    (hψ : AEStronglyMeasurable ψ μ) :
    AEStronglyMeasurable (fun p : X × Records n => acceptedAmplitude n A (ψ p.1) p.2)
      (μ.prod (recordMeasure n)) := by
  have hc : Continuous (fun p : EveSpace (Occupation (ABModes n)) E × Records n =>
      heterodyneAmplitude n p.1 p.2) :=
    (((continuous_opticalBra.comp (continuous_recordAmplitude n)).comp continuous_snd).clm_apply
      continuous_fst).const_smul _
  have hz : AEStronglyMeasurable (fun z : Records n => z) (recordMeasure n) :=
    continuous_id.aestronglyMeasurable
  have hm := hc.comp_aestronglyMeasurable (hψ.comp_fst.prodMk hz.comp_snd)
  convert hm.indicator (hA.preimage measurable_snd) using 1
  funext p
  by_cases hz : p.2 ∈ A
  · simp only [acceptedAmplitude, Set.indicator_of_mem hz,
      Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' A from hz)]
  · simp only [acceptedAmplitude, Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' A from hz)]

theorem acceptedAmplitude_memLp [SeparableSpace E] (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    MemLp (acceptedAmplitude n A ψ) 2 (recordMeasure n) := by
  have hm : AEStronglyMeasurable (acceptedAmplitude n A ψ) (recordMeasure n) :=
    (continuous_heterodyneAmplitude n ψ).aestronglyMeasurable.indicator hA
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := traceCLM.integrable_comp (integrable_acceptedDensity n hA (rankOneHermitian ψ))
  change Integrable (fun z => realTrace (acceptedDensity n A (rankOneHermitian ψ) z))
    (recordMeasure n) at hi
  simpa only [← acceptedAmplitude_density, rankOneHermitian_trace] using hi

theorem acceptedAmplitude_mass_le [SeparableSpace E] (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    (∫ z, ‖acceptedAmplitude n A ψ z‖ ^ 2 ∂recordMeasure n) ≤ ‖ψ‖ ^ 2 := by
  simpa only [← acceptedAmplitude_density, rankOneHermitian_trace, recordMeasure] using
    integral_acceptedDensity_trace_le n hA (rankOneHermitian_positive ψ)

def componentAmplitude (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix) :
    Records n → CanonicalCopy n := acceptedAmplitude n A (componentVector n Λ)

theorem componentAmplitude_literal (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (z : Records n) : componentAmplitude n A Λ z =
      A.indicator (fun z => ((Real.pi ^ n)⁻¹ : ℝ) • retainedVector n Λ z) z := rfl

theorem componentAmplitude_density (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (z : Records n) : rankOneHermitian (componentAmplitude n A Λ z) = componentDensity n A Λ z := by
  rw [componentAmplitude, acceptedAmplitude_density, ← componentInput_eq_rankOne]
  rfl

theorem componentAmplitude_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Records n => componentAmplitude n A p.1 p.2)
      ((CVQKD.Operator.normalizedMeasure n η).prod (recordMeasure n)) := by
  apply acceptedAmplitude_measurable_joint n hA
  exact (physicalEveEquiv n).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_fullCoherent n hn hη1)

theorem componentAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    MemLp (fun p : ParameterMatrix × Records n => componentAmplitude n A p.1 p.2) 2
      ((CVQKD.Operator.normalizedMeasure n η).prod (recordMeasure n)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (componentAmplitude_measurable_joint n hn hη1 hA)).mpr
  have hi := traceCLM.integrable_comp (componentDensity_integrable_joint n hn hη0 hη1 hA)
  change Integrable (fun p : ParameterMatrix × Records n => realTrace (componentDensity n A p.1 p.2))
    ((CVQKD.Operator.normalizedMeasure n η).prod (recordMeasure n)) at hi
  simpa only [← componentAmplitude_density, rankOneHermitian_trace] using hi

end CVQKD.Amplitude

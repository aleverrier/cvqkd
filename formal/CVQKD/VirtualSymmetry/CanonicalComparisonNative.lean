import CVQKD.VirtualSymmetry.CanonicalComparison
import CVQKD.TraceClass.FiniteImageIntegral

/-! Native finite-register integral form of the canonical comparison. Only
the fixed finite photon register is integrated in its trace-class space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter

namespace CVQKD.TraceClass.HermitianTC
variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I] {μ : Measure X}

/-- For the fixed finite register, the positive ambient density integral is
the ordinary Bochner integral in its actual complete trace-norm space. -/
theorem finite_densityIntegral_eq_integral {f : X → HermitianTC (EuclideanSpace ℂ I)}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    densityIntegral f μ = ∫ x, f x ∂μ := by
  let : CompleteSpace (HermitianTC (EuclideanSpace ℂ I)) := FiniteDimensional.complete ℝ _
  exact densityIntegral_comp (ContinuousLinearMap.id ℝ (HermitianTC (EuclideanSpace ℂ I))) hf hp

end CVQKD.TraceClass.HermitianTC

namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Pointwise canonical comparison using the native integral on the fixed
finite copy; the averaged components remain the original full optical outputs. -/
theorem canonicalDensity_gaussianDomination_native (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n))
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (hs : sandwich (evePhotonCutoff K) (operator ρ) = operator ρ) (ht : realTrace ρ ≤ 1)
    (z : Records n) :
    operator (canonicalDensity n K A ρ z) ≤ deFinettiCoefficient n K η •
      operator (∫ Λ, compressedComponentDensity n K A Λ z ∂normalizedMeasure n η) := by
  have h := canonicalDensity_gaussianDomination n hn K hη0 hη1 herr A hρ hs ht z
  rwa [finite_densityIntegral_eq_integral
    (compressedComponentDensity_integrable_parameter n hn K hη0 hη1 A z)
    (Eventually.of_forall (fun Λ => compressedComponentDensity_positive n K A Λ z))] at h

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- True X-marginals of the canonical density satisfy the Gaussian comparison
against the parameter-average X-marginal, with every integral justified. -/
theorem canonicalDensity_marginal_gaussianDomination_native (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (hs : sandwich (evePhotonCutoff K) (operator ρ) = operator ρ) (ht : realTrace ρ ≤ 1) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (∫ x, canonicalDensity n K A ρ (x,y)) ≤ deFinettiCoefficient n K η •
        operator (∫ x, ∫ Λ, compressedComponentDensity n K A Λ (x,y) ∂normalizedMeasure n η) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  let : CompleteSpace (ABFinite n K →L[ℂ] ABFinite n K) := ContinuousLinearMap.instCompleteSpace
  let : CompleteSpace (HermitianTC (ABFinite n K)) := FiniteDimensional.complete ℝ _
  have hc : Integrable (canonicalDensity n K A ρ)
      ((volume : Measure (Outcome n)).prod volume) := canonicalDensity_integrable n K hA ρ
  have ha : Integrable (fun z : Records n =>
      ∫ Λ, compressedComponentDensity n K A Λ z ∂normalizedMeasure n η)
      ((volume : Measure (Outcome n)).prod volume) :=
    (compressedComponentDensity_integrable_joint n hn K hη0 hη1 hA).integral_prod_right
  filter_upwards [hc.prod_left_ae, ha.prod_left_ae] with y hcy hay
  have hci := (operatorCLM (H := ABFinite n K)).integrable_comp hcy
  have hai := ((operatorCLM (H := ABFinite n K)).integrable_comp hay).smul (deFinettiCoefficient n K η)
  have h := integral_mono hci hai
    (fun x => canonicalDensity_gaussianDomination_native n hn K hη0 hη1 herr A hρ hs ht (x,y))
  simp only [Pi.smul_apply] at h
  rw [integral_smul] at h
  rw [(operatorCLM (H := ABFinite n K)).integral_comp_comm hcy,
    (operatorCLM (H := ABFinite n K)).integral_comp_comm hay] at h
  exact h

end CVQKD.VirtualSymmetry

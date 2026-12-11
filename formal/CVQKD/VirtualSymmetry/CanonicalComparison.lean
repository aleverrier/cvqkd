import CVQKD.VirtualSymmetry.CanonicalComparisonBase

/-! The measured finite-copy canonical state is dominated by the mixture of
the original full coherent component outputs after the one fixed compression. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The actual canonical purification, regrouped into AB and its full copy. -/
def canonicalInput (n K : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    HermitianTC (EveSpace (Occupation (ABModes n)) (CanonicalCopy n)) :=
  physicalToEve n (rankOneHermitian (canonicalVector n K (inputMarginal n K (toTC ρ))))

/-- Actual accepted canonical data followed by the fixed photon-copy channel. -/
def canonicalDensity (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    HermitianTC (ABFinite n K) :=
  photonCompressionCLM (ABModes n) K (acceptedDensity n A (canonicalInput n K ρ) z)

/-- The full unchanged component is measured first; only its retained output
is then passed through the fixed compression channel. -/
def compressedComponentDensity (n K : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (z : Records n) : HermitianTC (ABFinite n K) :=
  photonCompressionCLM (ABModes n) K (componentDensity n A Λ z)

theorem canonicalInput_positive (n K : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) : Positive (canonicalInput n K ρ) :=
  physicalToEve_positive n (rankOneHermitian_positive _)

theorem canonicalInput_trace (n K : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (hs : sandwich (evePhotonCutoff K) (operator ρ) = operator ρ) :
    realTrace (canonicalInput n K ρ) = realTrace ρ := by
  rw [canonicalInput, physicalToEve_trace, rankOneHermitian_trace]
  exact inputCanonical_norm_sq n K (toTC ρ) hρ hs

theorem canonicalDensity_positive (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    Positive (canonicalDensity n K A ρ z) :=
  photonCompressionCLM_positive _ _ (acceptedDensity_positive n A (canonicalInput_positive n K ρ) z)

theorem canonicalDensity_integrable (n K : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Integrable (canonicalDensity n K A ρ) (recordMeasure n) :=
  (photonCompressionCLM (ABModes n) K).integrable_comp
    (integrable_acceptedDensity n hA (canonicalInput n K ρ))

theorem canonicalDensity_mass_le (n K : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (hs : sandwich (evePhotonCutoff K) (operator ρ) = operator ρ) :
    (∫ z, realTrace (canonicalDensity n K A ρ z) ∂recordMeasure n) ≤ realTrace ρ := by
  have h := integral_acceptedDensity_trace_le n hA (canonicalInput_positive n K ρ)
  simpa only [canonicalDensity, photonCompressionCLM_trace, canonicalInput_trace n K hρ hs,
    recordMeasure] using h

theorem canonicalDensity_mass_le_one (n K : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (hs : sandwich (evePhotonCutoff K) (operator ρ) = operator ρ) (ht : realTrace ρ ≤ 1) :
    (∫ z, realTrace (canonicalDensity n K A ρ z) ∂recordMeasure n) ≤ 1 :=
  (canonicalDensity_mass_le n K hA hρ hs).trans ht

theorem compressedComponentDensity_positive (n K : ℕ) (A : Set (Records n))
    (Λ : ParameterMatrix) (z : Records n) : Positive (compressedComponentDensity n K A Λ z) :=
  photonCompressionCLM_positive _ _ (componentDensity_positive n A Λ z)

theorem compressedComponentDensity_integrable_parameter (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (A : Set (Records n)) (z : Records n) :
    Integrable (fun Λ => compressedComponentDensity n K A Λ z) (normalizedMeasure n η) :=
  (photonCompressionCLM (ABModes n) K).integrable_comp
    (integrable_acceptedDensity_parameter n A (integrable_componentInput n hn hη0 hη1) z)

theorem compressedComponentDensity_integrable_records (n K : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (Λ : ParameterMatrix) :
    Integrable (compressedComponentDensity n K A Λ) (recordMeasure n) :=
  (photonCompressionCLM (ABModes n) K).integrable_comp (componentDensity_integrable_records n hA Λ)

theorem compressedComponentDensity_integrable_joint (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    Integrable (fun p : ParameterMatrix × Records n => compressedComponentDensity n K A p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) :=
  (photonCompressionCLM (ABModes n) K).integrable_comp (componentDensity_integrable_joint n hn hη0 hη1 hA)

theorem compressedComponentDensity_mass_le (n K : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (Λ : ParameterMatrix) :
    (∫ z, realTrace (compressedComponentDensity n K A Λ z) ∂recordMeasure n) ≤
      ‖normalizedCoherent n Λ‖ ^ 2 := by
  simpa only [compressedComponentDensity, photonCompressionCLM_trace] using componentDensity_mass_le n hA Λ

theorem compressedComponentDensity_mass_le_one_ae (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, realTrace (compressedComponentDensity n K A Λ z) ∂recordMeasure n) ≤ 1 := by
  filter_upwards [ae_norm_fullCoherent n hn hη1] with Λ hΛ
  simpa only [hΛ, one_pow] using compressedComponentDensity_mass_le n K hA Λ

/-- Both the ordinary measurement and fixed compression commute with this
actual full-component mixture, pointwise in every pair of honest records. -/
theorem compressedComponentDensity_mixture (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (A : Set (Records n)) (z : Records n) :
    densityIntegral (fun Λ => compressedComponentDensity n K A Λ z) (normalizedMeasure n η) =
      photonCompressionCLM (ABModes n) K
        (acceptedDensity n A (physicalToEve n
          (densityIntegral (fun Λ => rankOneHermitian (normalizedCoherent n Λ))
            (normalizedMeasure n η))) z) := by
  rw [← componentInput_densityIntegral n hn hη0 hη1,
    acceptedDensity_densityIntegral n A (integrable_componentInput n hn hη0 hη1)
      (Eventually.of_forall (componentInput_positive n)) z,
    photonCompression_densityIntegral (ABModes n) K
      (integrable_acceptedDensity_parameter n A (integrable_componentInput n hn hη0 hη1) z)
      (Eventually.of_forall (fun Λ => componentDensity_positive n A Λ z))]
  rfl

set_option maxHeartbeats 800000 in
/-- The canonical accepted finite-copy density is dominated by the average
of compressed original full components. The displayed constant is exactly c_dF. -/
theorem canonicalDensity_gaussianDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n))
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (hs : sandwich (evePhotonCutoff K) (operator ρ) = operator ρ) (ht : realTrace ρ ≤ 1)
    (z : Records n) :
    operator (canonicalDensity n K A ρ z) ≤ deFinettiCoefficient n K η •
      operator (densityIntegral (fun Λ => compressedComponentDensity n K A Λ z)
        (normalizedMeasure n η)) := by
  rw [compressedComponentDensity_mixture n hn K hη0 hη1 A z]
  by_cases hz : z ∈ A
  · let Φ : HermitianTC (PhysicalSpace n) →L[ℝ] HermitianTC (ABFinite n K) :=
      (photonCompressionCLM (ABModes n) K).comp
        ((rawDensityCLM (E := CanonicalCopy n) n z).comp (physicalToEve n))
    have hΦ : ∀ T, Positive T → Positive (Φ T) := by
      intro T hT
      change Positive (photonCompressionCLM (ABModes n) K
        (rawDensity n (physicalToEve n T) z))
      exact photonCompressionCLM_positive (ABModes n) K
        (rawDensity_positive n (physicalToEve_positive n hT) z)
    have hdom : operator (rankOneHermitian (canonicalVector n K (inputMarginal n K (toTC ρ)))) ≤
        operator (deFinettiCoefficient n K η •
          densityIntegral (fun Λ => rankOneHermitian (normalizedCoherent n Λ)) (normalizedMeasure n η)) := by
      rw [map_smul, fullCoherent_densityIntegral_operator n hn hη0 hη1]
      exact physicalCanonicalGaussianDomination n hn K hη0 hη1 herr (toTC ρ) hρ hs ht
    have h := positiveMap_operator_mono Φ.toLinearMap hΦ hdom
    rw [Φ.toLinearMap.map_smul, map_smul] at h
    simpa only [canonicalDensity, canonicalInput, acceptedDensity, Set.indicator_of_mem hz,
      Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe, rawDensityCLM_apply] using h
  · simp only [canonicalDensity, acceptedDensity, Set.indicator_of_notMem hz, map_zero, smul_zero, le_refl]

end CVQKD.VirtualSymmetry

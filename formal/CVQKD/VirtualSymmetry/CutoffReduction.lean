import CVQKD.VirtualSymmetry.ComponentDomination
import CVQKD.VirtualSymmetry.CanonicalComparisonNative
import CVQKD.VirtualSymmetry.FiniteTransfer
import CVQKD.VirtualSymmetry.ControlledTransportTheorem
import CVQKD.VirtualSymmetry.ControlledPhysicalTransport

/-! Continuous-outcome virtual symmetry for physically cutoff-supported
inputs. The only unproved analytic data are the explicit component
certificates. Every optical, compression, integration, recovery, norm and
controlled-record identity is discharged by the concrete checked maps.
This is a reduction conditional on certificates, not the full security theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem deFinettiCoefficient_pos (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    0 < deFinettiCoefficient n K η :=
  div_pos (normalizingMass_pos n hn hη0 hη1) (sub_pos.mpr herr)

set_option maxHeartbeats 1000000 in
/-- Apply the unchanged checked continuous transfer theorem to the actual
finite-copy canonical density and averaged full-component certificates. -/
theorem cutoffFiniteWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η δ b : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (hδ : 0 ≤ δ)
    (cert : ComponentCertificates n η A δ b)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (hs : sandwich (evePhotonCutoff K) (operator ρ) = operator ρ) (ht : realTrace ρ ≤ 1) :
    ∃ W : Records n → HermitianTC (ABFinite n K),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)),
        operator (∫ x, W (x,y) ∂volume) ≤
          (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator (certificateReference n K cert y)) ∧
      Integrable (fun z => ‖canonicalDensity n K A ρ z - W z‖) (recordMeasure n) ∧
      (∫ z, ‖canonicalDensity n K A ρ z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * δ) := by
  have hc := (deFinettiCoefficient_pos n hn K hη0 hη1 herr).le
  have hb : 0 ≤ (2 : ℝ) ^ b := (Real.rpow_pos_of_pos (by norm_num) b).le
  let B := fun y => (2 : ℝ) ^ b • certificateReference n K cert y
  have hB := certificateReference_integrable n hn K hη0 hη1 cert
  have hBm : AEStronglyMeasurable B (volume : Measure (Outcome n)) :=
    hB.aestronglyMeasurable.const_smul ((2 : ℝ) ^ b)
  have hBp : ∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (B y) :=
    (certificateReference_positive n hn K hη0 hη1 cert).mono fun _ h => h.smul hb
  have hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (thetaTildeY n K cert y) ≤ operator (B y) := by
    simpa only [B, map_smul] using thetaTildeY_domination n hn K hη0 hη1 cert
  obtain ⟨W, hi, hp, hm, hd, hei, he⟩ := finiteTraceNorm_dominationTransfer
    (canonicalDensity n K A ρ) (thetaY n K η A) (thetaTildeY n K cert) B
    (deFinettiCoefficient n K η) δ hc hδ
    (canonicalDensity_integrable n K hA ρ)
    (Filter.Eventually.of_forall (canonicalDensity_positive n K A ρ))
    (canonicalDensity_mass_le_one n K hA hρ hs ht)
    (thetaY_integrable n hn K hη0 hη1 hA).aestronglyMeasurable
    (thetaTildeY_integrable n hn K hη0 hη1 cert).aestronglyMeasurable hBm
    (thetaY_positive n hn K hη0 hη1 hA)
    (thetaTildeY_positive n hn K hη0 hη1 cert) hBp
    (canonicalDensity_marginal_gaussianDomination_native n hn K hη0 hη1 herr hA hρ hs ht)
    (thetaY_error_integrable n hn K hη0 hη1 hA cert)
    (thetaY_error_le n hn K hη0 hη1 hA cert) hdom
  refine ⟨W, hi, hp, hm, ?_, hei, he⟩
  simpa only [B, map_smul, smul_smul] using hd

set_option maxHeartbeats 1600000 in
/-- Exact cutoff-input reduction for the actual UNSYMMETRISED accepted
heterodyne output with both honest records and unrestricted separable Eve.
The explicit component certificates are the only remaining analytic premise. -/
theorem cutoffInputReduction [SeparableSpace E] [Nontrivial E]
    (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (δ b : ℝ) (hδ : 0 ≤ δ) (cert : ComponentCertificates n η A δ b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    CutoffReductionConclusion n K η δ b A cert.width (ofPositive ρ hρ) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  obtain ⟨e0, he0⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
  let Φ := physicalRecoveryCLM n K ρ hρ hs e0 he0
  let U := (fixedEnsemble n K).unitary
  let ω := canonicalDensity n K A (ofPositive ρ hρ)
  obtain ⟨W, hi, hp, hm, hd, _hei, he⟩ :=
    cutoffFiniteWitness n hn K hη0 hη1 herr hA hδ cert
      (ρ := ofPositive ρ hρ) hρ hs ht
  obtain ⟨hΦ, hΦt, hΦc⟩ := physicalRecovery_transport_capabilities n K ρ hρ hs e0 he0
  have hω : Integrable ω (recordMeasure n) := canonicalDensity_integrable n K hA _
  have result := controlledTransport n U Φ hΦ hΦt hΦc
    cert.width_measurable cert.width_positive
    (compressedReference_measurable n K cert) (compressedReference_positive n K cert)
    (compressedReference_trace n K cert) hω hi hp hm he hd
  have hinv (j : Flag n K) (z : Records n) :
      z ∈ A ↔ (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A := by
    simpa only [MeasurableEquiv.apply_symm_apply] using
      hAi ((fixedEnsemble n K).unitary j)
        ((recordAction n ((fixedEnsemble n K).unitary j)).symm z)
  have hactual (z : Records n) : controlledImage n U Φ ω z = acceptedDensity n A (ofPositive ρ hρ) z :=
    controlledImage_canonicalDensity n K ρ hρ hs e0 he0 A hinv z
  refine ⟨controlledImage n U Φ W, fun Λ => discardedMap Φ (compressedReference n K cert Λ),
    result.witness_integrable, result.witness_positive, result.witness_mass, ?_, ?_,
    result.component_measurable, result.component_normalized, ?_,
    result.reference_integrable, result.reference_positive, result.reference_mass, result.marginal_le⟩
  · simpa only [hactual, recordMeasure] using result.error_integrable
  · simpa only [hactual, recordMeasure] using result.error_le
  · exact transportedGaussianReference_fiber_integrable n cert.width_measurable cert.width_positive
      (compressedReference_measurable n K cert) (compressedReference_positive n K cert)
      (compressedReference_trace n K cert) (discardedMap Φ)

end CVQKD.VirtualSymmetry

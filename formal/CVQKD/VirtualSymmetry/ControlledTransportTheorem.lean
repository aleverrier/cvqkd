import CVQKD.VirtualSymmetry.ControlledTransportMarginal

/-! Complete generic finite-input channel and controlled-flag transport,
with explicit constructed witness and actual Gaussian-mixture reference.
Map positivity, trace preservation and classicality are component capabilities;
no endpoint identity, marginal-order conclusion or norm estimate is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant
variable {L I J E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Properties of the literal constructed transported fields. -/
structure ControlledTransportProperties (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (s : L → ℝ) (σ : L → FiniteReference (I := I)) (μ : Measure L)
    (ω w : Outcome n × Outcome n → FiniteReference (I := I)) (ε d : ℝ) : Prop where
  witness_integrable : Integrable (controlledImage n U Φ w) (volume.prod volume)
  witness_positive : ∀ᵐ z ∂volume.prod volume, Positive (controlledImage n U Φ w z)
  witness_mass : (∫ z, realTrace (controlledImage n U Φ w z) ∂volume.prod volume) ≤ 1
  error_integrable : Integrable
    (fun z => ‖controlledImage n U Φ ω z - controlledImage n U Φ w z‖) (volume.prod volume)
  error_le : (∫ z, ‖controlledImage n U Φ ω z - controlledImage n U Φ w z‖
    ∂volume.prod volume) ≤ ε
  component_measurable : AEStronglyMeasurable (fun l => discardedMap Φ (σ l)) μ
  component_normalized : ∀ᵐ l ∂μ,
    Positive (discardedMap Φ (σ l)) ∧ realTrace (discardedMap Φ (σ l)) = 1
  reference_integrable : Integrable (transportedGaussianReference n s σ μ (discardedMap Φ)) volume
  reference_positive : ∀ᵐ y ∂volume, Positive (transportedGaussianReference n s σ μ (discardedMap Φ) y)
  reference_mass : (∫ y, realTrace (transportedGaussianReference n s σ μ (discardedMap Φ) y)
    ∂volume) = 1
  marginal_le : ∀ᵐ y ∂volume,
    operator (densityIntegral (fun x => controlledImage n U Φ w (x,y)) volume) ≤
      d • operator (transportedGaussianReference n s σ μ (discardedMap Φ) y)

/-- Constructive transport from the fixed finite canonical input through the
actual channel, the controlled honest-record change, and flag discard. -/
theorem controlledTransport (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    (hc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    {ω w : Outcome n × Outcome n → FiniteReference (I := I)}
    (hω : Integrable ω (volume.prod volume)) (hw : Integrable w (volume.prod volume))
    (hwp : ∀ᵐ z ∂volume.prod volume, Positive (w z))
    (hwm : (∫ z, realTrace (w z) ∂volume.prod volume) ≤ 1)
    {ε d : ℝ} (hε : (∫ z, ‖ω z - w z‖ ∂volume.prod volume) ≤ ε)
    (hd : ∀ᵐ y ∂volume, operator (∫ x, w (x,y) ∂volume) ≤
      d • operator (finiteGaussianReference n s σ μ y)) :
    ControlledTransportProperties n U Φ s σ μ ω w ε d := by
  have hΦ' : ∀ T, Positive T → Positive (discardedMap Φ T) :=
    fun _ h => discardedMap_positive Φ hΦ h
  have ht' : ∀ T, Positive T → realTrace (discardedMap Φ T) = realTrace T :=
    fun _ h => discardedMap_trace Φ ht h
  have hc' := transported_reference_normalized hσ hσ0 hσ1 (discardedMap Φ) hΦ' ht'
  refine
    { witness_integrable := controlledImage_integrable n U Φ hw
      witness_positive := controlledImage_positive n U Φ hΦ hwp
      witness_mass := ?_
      error_integrable := ((controlledImage_integrable n U Φ hω).sub
        (controlledImage_integrable n U Φ hw)).norm
      error_le := (controlledImage_error_integral_le n U Φ hΦ ht hc hω hw).trans hε
      component_measurable := hc'.1
      component_normalized := hc'.2
      reference_integrable := transportedGaussianReference_integrable n hs hs0 hσ hσ0 hσ1
        (discardedMap Φ) hΦ'
      reference_positive := transportedGaussianReference_positive n hs hs0 hσ hσ0 hσ1
        (discardedMap Φ) hΦ'
      reference_mass := transportedGaussianReference_trace n hs hs0 hσ hσ0 hσ1
        (discardedMap Φ) hΦ' ht'
      marginal_le := controlledImage_gaussian_marginal_le n U hs hs0 hσ hσ0 hσ1
        Φ hΦ hc hw hwp d hd }
  rw [controlledImage_trace_integral n U Φ ht hw hwp]
  exact hwm

end CVQKD.VirtualSymmetry

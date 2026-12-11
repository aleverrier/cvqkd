import CVQKD.Parallel.Reconciliation.PrehashProtocol
import CVQKD.Parallel.Reconciliation.UpstreamBounds
import CVQKD.VirtualSymmetry.ArbitraryInputReduction

/-! Direct adapter from the existing arbitrary-input reduction to the actual
pre-hashing protocol. This is a CONDITIONAL formal deduction: the original
ComponentCertificates remain explicit unproved analytic inputs. Reconciliation,
full-record transport, reference normalization, and leakage are proved here;
no privacy amplification or final security theorem is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
  CVQKD.Fock CVQKD.Operator CVQKD.Energy CVQKD.Heterodyne CVQKD.Purification
namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : ReconciliationProtocol n m r q F)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

/-- The unchanged continuous-resource approximation error of the existing
arbitrary-input theorem, using the same inclusive energy cutoff. -/
def continuousResourceError (K : ℕ) (η δ : ℝ) : ℝ :=
  photonBallTail (2*n) (K+1) P.energyRadius +
    2 * Real.sqrt (photonBallTail (2*n) (K+1) P.energyRadius) +
    2 * Real.sqrt (deFinettiCoefficient n K η * δ)

/-- From the existing arbitrary-input reduction to the actual pre-hashing
witness. Every source certificate is explicit. The real output is formed
from the raw full optical density, and the witness uses the SAME good kernel. -/
theorem arbitraryInput_prehash
    (K : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n K η < 1) (δ b : ℝ) (hδ : 0 ≤ δ)
    (cert : ComponentCertificates n η (virtualGramEvent n P.rectangle.region) δ b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (ht : (trace ρ).re ≤ 1) :
    ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
      Integrable W (recordMeasure n) ∧
      (∀ᵐ p ∂recordMeasure n, Positive (W p)) ∧
      (∫ p, realTrace (W p) ∂recordMeasure n) ≤ 1 ∧
      (∀ Q, Positive (P.prehashReference cert.width σ (normalizedMeasure n η) Q)) ∧
      (∑ Q, realTrace (P.prehashReference cert.width σ (normalizedMeasure n η) Q)) = 1 ∧
      (∀ i, Positive (P.goodKernel.mapDensity W (recordMeasure n) i)) ∧
      (∑ i, realTrace (P.goodKernel.mapDensity W (recordMeasure n) i)) ≤ 1 ∧
      (∀ z Q, operator (P.goodKernel.mapDensity W (recordMeasure n) (z,Q)) ≤
        P.prehashCoefficient (deFinettiCoefficient n K η * (2 : ℝ) ^ b) •
          operator (P.prehashReference cert.width σ (normalizedMeasure n η) Q)) ∧
      (∑ i, ‖P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) i -
        P.goodKernel.mapDensity W (recordMeasure n) i‖) ≤
          P.continuousResourceError K η δ := by
  let : IsProbabilityMeasure (normalizedMeasure n η) :=
    (normalizedGaussianDomination n P.four_le_n K hη0 hη1 herr).1
  have hA := measurableSet_virtualGramEvent n P.rectangle
  have result := arbitraryInputReduction n P.four_le_n K η hη0 hη1 herr
    (virtualGramEvent n P.rectangle.region) hA P.virtual_event_invariant
    P.energyRadius P.energyRadius_pos P.virtual_event_energy_bound
    δ b hδ cert ρ hρ ht
  obtain ⟨W, σ, hi, hp, hm, _hei, he, hσm, hσn, _hfi, _hri, _hrp, _hrm, hd⟩ := result
  have hσp : ∀ᵐ Λ ∂normalizedMeasure n η, Positive (σ Λ) := hσn.mono (fun _ h => h.1)
  have hσt : ∀ᵐ Λ ∂normalizedMeasure n η, realTrace (σ Λ) = 1 := hσn.mono (fun _ h => h.2)
  have hReal := integrable_acceptedDensity n hA (ofPositive ρ hρ)
  have hRealP : ∀ᵐ p ∂recordMeasure n,
      Positive (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ) p) :=
    Filter.Eventually.of_forall (acceptedDensity_positive n _ hρ)
  have hfinal := P.fullWitness_prehash cert.width_measurable cert.width_positive
    hσm hσp hσt
    (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ)) W
    hReal hi hRealP hp hm (deFinettiCoefficient n K η * (2 : ℝ) ^ b)
    (P.continuousResourceError K η δ) he hd
  have hsame : P.goodKernel.mapDensity
      (acceptedDensity n (virtualGramEvent n P.rectangle.region) (ofPositive ρ hρ))
      (recordMeasure n) =
      P.goodKernel.mapDensity (rawDensity n (ofPositive ρ hρ)) (recordMeasure n) :=
    P.goodKernel_virtual_indicator_eq _
  rw [hsame] at hfinal
  exact ⟨W, σ, hi, hp, hm, hfinal⟩

end ReconciliationProtocol
end CVQKD.Parallel.Reconciliation

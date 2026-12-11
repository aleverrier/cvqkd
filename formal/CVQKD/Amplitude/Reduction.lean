import CVQKD.Amplitude.RecoveryDomain
import CVQKD.Energy.RecordedTruncation
import CVQKD.Parallel.Reconciliation.Upstream
import CVQKD.Integration.ProtocolSecurity

/-! The amplitude route for arbitrary mixed trace-class inputs. This first
endpoint uses the preserved energy bound; the actual Gaussian certificate is
discharged in the protocol-specialized theorem below. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Energy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

theorem arbitraryAmplitudeReduction (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (R : ℝ) (hR : 0 < R) (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (ht : (trace ρ).re ≤ 1) :
    ArbitraryInputConclusion n K η ε b R A cert.width (ofPositive ρ hρ) := by
  let T := ofPositive ρ hρ
  let TK := photonTruncate K T
  have hT : Positive T := hρ
  have hTK : Positive TK := photonTruncate_positive K hT
  have htK : realTrace TK ≤ 1 := (photonTruncate_trace_le K hT).trans ht
  have result := cutoffAmplitudeReduction n hn K η hη0 hη1 herr A hA hAi ε b cert
    (toTC TK) hTK (photonTruncate_supported K T) htK
  change CutoffReductionConclusion n K η ε b A cert.width TK at result
  obtain ⟨W, σPrime, hi, hp, hm, hei, he, hσm, hσn, hfi, hri, hrp, hrm, hd⟩ := result
  have hiT := integrable_acceptedDensity n hA T
  have hiK := integrable_acceptedDensity n hA TK
  have hie := (hiT.sub hiK).norm
  have henergy := recordedTruncation_error n (by omega) K hR.le hA hB hT ht
  refine ⟨W, σPrime, hi, hp, hm, (hiT.sub hi).norm, ?_, hσm, hσn, hfi, hri, hrp, hrm, hd⟩
  calc
    _ ≤ ∫ z, (‖acceptedDensity n A T z - acceptedDensity n A TK z‖ +
        ‖acceptedDensity n A TK z - W z‖) ∂recordMeasure n :=
      integral_mono (hiT.sub hi).norm (hie.add hei)
        (fun z => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A TK z‖ ∂recordMeasure n) +
        ∫ z, ‖acceptedDensity n A TK z - W z‖ ∂recordMeasure n := integral_add hie hei
    _ ≤ _ := add_le_add henergy he

end CVQKD.Amplitude

namespace CVQKD.Integration.ReconciliationProtocol
open CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components
  CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Operator CVQKD.Parallel.Probability
  CVQKD.Parallel.Reconciliation CVQKD.Energy
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.Parallel.Reconciliation.ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Actual all-attack continuous resource through coherent amplitudes.
The certificate, reconstruction, spectra and recovery are constructed; the
confidence Holevo upper bound is the unchanged parameter-selection premise. -/
theorem actual_amplitude_continuous_resource
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ confidenceSet n u P.rectangle.lower P.rectangle.upper →
        componentCovarianceHolevoBits Λ ≤ chiBar)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (htrace : (trace ρ).re ≤ 1) :
    ArbitraryInputConclusion n cutoff η (amplitudeError t u) (certificateExponent n chiBar t)
      P.energyRadius (virtualGramEvent n P.rectangle.region) bobVariance (ofPositive ρ hρ) := by
  let cert := actualAmplitudeCertificates n P.four_le_n η hη0 hη1 t u chiBar ht hu hun
    P.rectangle.lower P.rectangle.upper hchi
  have hAi : AcceptanceInvariant n (gramAcceptance n P.rectangle.lower P.rectangle.upper) := by
    rw [gramAcceptance_agreement n P.rectangle]
    exact P.virtual_event_invariant
  have hB : ∀ z ∈ gramAcceptance n P.rectangle.lower P.rectangle.upper,
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ P.energyRadius := by
    rw [gramAcceptance_agreement n P.rectangle]
    exact P.virtual_event_energy_bound
  have result := arbitraryAmplitudeReduction n P.four_le_n cutoff η hη0 hη1 herr
    (gramAcceptance n P.rectangle.lower P.rectangle.upper)
    (measurableSet_gramAcceptance n P.rectangle.lower P.rectangle.upper)
    hAi P.energyRadius P.energyRadius_pos hB
    (amplitudeError t u) (certificateExponent n chiBar t) cert ρ hρ htrace
  change ArbitraryInputConclusion n cutoff η (amplitudeError t u) (certificateExponent n chiBar t)
    P.energyRadius (gramAcceptance n P.rectangle.lower P.rectangle.upper) bobVariance (ofPositive ρ hρ) at result
  simpa only [gramAcceptance_agreement n P.rectangle] using result

end CVQKD.Integration.ReconciliationProtocol

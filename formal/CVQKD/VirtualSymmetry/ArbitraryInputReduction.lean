import CVQKD.Energy.RecordedTruncation
import CVQKD.VirtualSymmetry.CutoffReduction

/-! Arbitrary-input continuous virtual-symmetry reduction. The actual energy
estimate is added once at the output, then the unchanged cutoff theorem is
applied to the unnormalized mathematical photon sandwich. The existing
component certificates remain explicit hypotheses. This is not a complete
protocol-security theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne CVQKD.Energy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

/-- Full XYE witness and normalized reference for every subnormalized positive
trace-class input, with the exact additive Gamma-tail energy error. -/
theorem arbitraryInputReduction
    (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (R : ℝ) (hR : 0 < R) (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    (δ b : ℝ) (hδ : 0 ≤ δ) (cert : ComponentCertificates n η A δ b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (ht : (trace ρ).re ≤ 1) :
    ArbitraryInputConclusion n K η δ b R A cert.width (ofPositive ρ hρ) := by
  let T := ofPositive ρ hρ
  let TK := photonTruncate K T
  have hT : Positive T := hρ
  have hTK : Positive TK := photonTruncate_positive K hT
  have htK : realTrace TK ≤ 1 := (photonTruncate_trace_le K hT).trans ht
  have hsame : ofPositive (toTC TK) hTK = TK := rfl
  have result := cutoffInputReduction n hn K η hη0 hη1 herr A hA hAi δ b hδ cert
    (toTC TK) hTK (photonTruncate_supported K T) htK
  rw [hsame] at result
  obtain ⟨W, σPrime, hi, hp, hm, hei, he, hσm, hσn, hfi, hri, hrp, hrm, hd⟩ := result
  have hiT := integrable_acceptedDensity n hA T
  have hiK := integrable_acceptedDensity n hA TK
  have hie := (hiT.sub hiK).norm
  have henergy := recordedTruncation_error n (by omega) K hR.le hA hB hT ht
  refine ⟨W, σPrime, hi, hp, hm, (hiT.sub hi).norm, ?_,
    hσm, hσn, hfi, hri, hrp, hrm, hd⟩
  calc
    _ ≤ ∫ z, (‖acceptedDensity n A T z - acceptedDensity n A TK z‖ +
        ‖acceptedDensity n A TK z - W z‖) ∂recordMeasure n :=
      integral_mono (hiT.sub hi).norm (hie.add hei)
        (fun z => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A TK z‖ ∂recordMeasure n) +
        ∫ z, ‖acceptedDensity n A TK z - W z‖ ∂recordMeasure n := integral_add hie hei
    _ ≤ _ := add_le_add henergy he

end CVQKD.VirtualSymmetry

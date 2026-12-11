import CVQKD.Amplitude.FiniteFrame
import CVQKD.VirtualSymmetry.CanonicalComparisonBase
import CVQKD.Operator.FiniteEnergy

/-! Finite-frame reconstruction for the actual flagged-twirl canonical
purification and the original full normalized Gaussian family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator
  CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant CVQKD.Fock CVQKD.Resolution

theorem gaussianCoefficient_pos (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    0 < deFinettiCoefficient n K η :=
  div_pos (normalizingMass_pos n hn hη0 hη1) (sub_pos.mpr herr)

theorem normalizedOperator_cutoff_commutation (n : ℕ) (hn : 4 ≤ n)
    (K : ℕ) {η : ℝ} (hη1 : η < 1) :
    normalizedOperator n η ∘L pairCutoffProjection n K =
      pairCutoffProjection n K ∘L normalizedOperator n η := by
  simp only [normalizedOperator, smul_comp, comp_smul]
  rw [truncatedOperator_cutoff_commutation n hn K hη1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every physically cutoff-supported subnormalised input supplies actual
complex coefficients. The ambient inverse identity uses cutoff commutation;
the Gaussian kets are never photon projected. -/
theorem actualCanonical_reconstruction (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ h : PhysicalSpace n, h ∈ pairCutoff n K ∧
      normalizedOperator n η h = canonicalVector n K (inputMarginal n K ρ) ∧
      MemLp (fun Λ => inner ℂ (normalizedCoherent n Λ) h) 2 (normalizedMeasure n η) ∧
      Integrable (fun Λ => inner ℂ (normalizedCoherent n Λ) h • normalizedCoherent n Λ)
        (normalizedMeasure n η) ∧
      (∫ Λ, inner ℂ (normalizedCoherent n Λ) h • normalizedCoherent n Λ
        ∂normalizedMeasure n η) = canonicalVector n K (inputMarginal n K ρ) ∧
      (∫ Λ, ‖inner ℂ (normalizedCoherent n Λ) h‖ ^ 2 ∂normalizedMeasure n η) =
        (inner ℂ h (normalizedOperator n η h)).re ∧
      (∫ Λ, ‖inner ℂ (normalizedCoherent n Λ) h‖ ^ 2 ∂normalizedMeasure n η) ≤
        deFinettiCoefficient n K η := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hm := aestronglyMeasurable_fullCoherent n hn hη1
  have hψ := fixed_vector_mem_pairCutoff n (by omega) K
    (canonicalVector n K (inputMarginal n K ρ))
    (canonicalVector_fixed n K (inputMarginal_positive n K ρ hρ))
    (canonicalVector_total_support n K _)
  have hdom := (normalizedGaussianDomination n hn K hη0 hη1 herr).2.2.2.2.2.1
  obtain ⟨h, hmem, he, _hnorm, _hai, hasi, hvi, hre, hen, hbound⟩ :=
    finiteFrame_reconstruction (pairCutoff n K) (normalizedCoherent n) hm
      (ae_norm_fullCoherent n hn hη1) (normalizedOperator n η)
      (normalizedOperator_eq_full_mixture n hn hη0 hη1)
      (gaussianCoefficient_pos n hn K hη0 hη1 herr)
      (normalizedOperator_cutoff_commutation n hn K hη1) hdom hψ
  refine ⟨h, hmem, he, (memLp_two_iff_integrable_sq_norm (hm.inner aestronglyMeasurable_const)).mpr hasi,
    hvi, hre, hen, ?_⟩
  rw [inputCanonical_norm_sq n K ρ hρ hs] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left ht
    (gaussianCoefficient_pos n hn K hη0 hη1 herr).le).trans_eq (mul_one _))

end CVQKD.Amplitude

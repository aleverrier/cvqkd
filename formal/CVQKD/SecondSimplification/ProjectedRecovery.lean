import CVQKD.SecondSimplification.ProjectionCP
import CVQKD.Amplitude.RecoveryDomain

/-! Full-copy auxiliary recovery by projection followed by the existing finite
recovery. The full-copy vacuum fallback is absent. The finite recovery's
internal support-complement fallback and input-first transpose convention remain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator CVQKD.Amplitude CVQKD.VirtualSymmetry
  CVQKD.Channels ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The actual finite canonical-copy projection; no complementary state is added. -/
def copyProjectionCLM (n K : ℕ) : HermitianTC (CanonicalCopy n) →L[ℝ] HermitianTC (ABFinite n K) :=
  sandwichCLM (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint

theorem copyProjectionCLM_positive (n K : ℕ) {T : HermitianTC (CanonicalCopy n)}
    (hT : Positive T) : Positive (copyProjectionCLM n K T) := sandwichMap_positive _ hT

theorem copyProjectionCLM_trace_le (n K : ℕ) {T : HermitianTC (CanonicalCopy n)}
    (hT : Positive T) : realTrace (copyProjectionCLM n K T) ≤ realTrace T := by
  have hC : ‖(cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [adjoint.norm_map] using isometry_norm_le (cutoffInclude (ABModes n) K)
  have hb := sandwichMap_trace_le (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint hT
  have hs : ‖(cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint]
  exact hb.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hT.trace_nonneg)

theorem copyProjectionCLM_norm_le (n K : ℕ) (T : HermitianTC (CanonicalCopy n)) :
    ‖copyProjectionCLM n K T‖ ≤ ‖T‖ :=
  sandwichMap_contraction _
    (by simpa only [adjoint.norm_map] using isometry_norm_le (cutoffInclude (ABModes n) K)) T

/-- The complex-linear map whose Hermitian action is used on witnesses. -/
def projectedRecovery (n K : ℕ) (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (e0 : E) :
    TC (CanonicalCopy n) →ₗ[ℂ] TC (Blocks (Flag n K) E) :=
  projectedCPMap (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
    (physicalRecovery n K ρ e0)

def projectedRecoveryCLM (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1) :
    HermitianTC (CanonicalCopy n) →L[ℝ] HermitianTC (Blocks (Flag n K) E) :=
  (physicalRecoveryCLM n K ρ hρ hs e0 he0).comp (copyProjectionCLM n K)

theorem projectedRecoveryCLM_toTC (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (CanonicalCopy n)) :
    toTC (projectedRecoveryCLM n K ρ hρ hs e0 he0 T) = projectedRecovery n K ρ e0 (toTC T) := rfl

/-- CP is checked at every finite ancillary size on the full-copy domain. -/
theorem projectedRecovery_completely_positive (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (L : Type) [Fintype L] (T : TC (Blocks L (CanonicalCopy n))) (hT : T.val.IsPositive) :
    (finiteAmplification (projectedRecovery n K ρ e0) L T).val.IsPositive :=
  projectedCPMap_completely_positive _ _ (physicalRecovery_spec n K ρ hρ hs e0 he0).1 L T hT

/-- Only the auxiliary map is trace nonincreasing. -/
theorem projectedRecoveryCLM_trace_le (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    {T : HermitianTC (CanonicalCopy n)} (hT : Positive T) :
    realTrace (projectedRecoveryCLM n K ρ hρ hs e0 he0 T) ≤ realTrace T := by
  change realTrace (physicalRecoveryCLM n K ρ hρ hs e0 he0 (copyProjectionCLM n K T)) ≤ _
  rw [physicalRecoveryCLM_trace]
  exact copyProjectionCLM_trace_le n K hT

theorem projectedRecoveryCLM_norm_le (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (CanonicalCopy n)) :
    ‖projectedRecoveryCLM n K ρ hρ hs e0 he0 T‖ ≤ ‖T‖ :=
  (physicalRecoveryCLM_norm_le n K ρ hρ hs e0 he0 _).trans (copyProjectionCLM_norm_le n K T)

theorem projectedRecoveryCLM_classical (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (CanonicalCopy n)) :
    FlagDiagonal (toTC (projectedRecoveryCLM n K ρ hρ hs e0 he0 T)) :=
  physicalRecoveryCLM_classical n K ρ hρ hs e0 he0 _

/-- Literal projected canonical density. -/
def projectedCanonicalDensity (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) : HermitianTC (ABFinite n K) :=
  copyProjectionCLM n K (acceptedDensity n A (canonicalInput n K ρ) z)

theorem projectedCanonicalDensity_integrable (n K : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Integrable (projectedCanonicalDensity n K A ρ) (recordMeasure n) :=
  (copyProjectionCLM n K).integrable_comp (integrable_acceptedDensity n hA _)

/-- Inclusion of the projected true field recovers it exactly on its proved
support; this identity is not imposed on arbitrary witness fields. -/
theorem projectedCanonicalDensity_reinclude (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    sandwichMap (cutoffInclude (ABModes n) K).toContinuousLinearMap
      (projectedCanonicalDensity n K A ρ z) = acceptedDensity n A (canonicalInput n K ρ) z := by
  obtain ⟨v,hv⟩ := canonicalAmplitude_copy_support n K A ρ z
  rw [projectedCanonicalDensity, ← canonicalAmplitude_density, ← hv]
  change sandwichMap _ (sandwichMap _ (rankOneHermitian _)) = _
  rw [sandwichMap_rankOneHermitian]
  have hi : (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K v) = v := by
    change ((cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint ∘L
      (cutoffInclude (ABModes n) K).toContinuousLinearMap) v = v
    rw [LinearIsometry.adjoint_comp_self]
    rfl
  rw [hi, sandwichMap_rankOneHermitian]
  rfl

/-- The fixed compression exactly removes the already-proved canonical copy
inclusion after ordinary full optical measurement. -/
theorem projection_measured_canonical (n K : ℕ) (x : Space (ABModes n))
    (M : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    crossMap (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (crossMap (eveBra x) (eveBra x)
        (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (rankOneTC (canonicalVector n K M) (canonicalVector n K M)))) =
      rankOneTC
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M)))
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M))) := by
  rw [crossMap_rankOne, crossMap_rankOne]
  change crossMap (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
    (rankOneTC (eveBra x (physicalEveEquiv n (physicalEmbed n K (vec _))))
      (eveBra x (physicalEveEquiv n (physicalEmbed n K (vec _))))) = _
  rw [eveBra_physicalEmbed_vec]
  let y := contractedVector (fun a : ABIndex n K => x a.val)
    (canonicalMatrix (physicalTwirl n K M))
  rw [crossMap_rankOne]
  have hi : (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K y) = y := by
    change ((cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint ∘L
      (cutoffInclude (ABModes n) K).toContinuousLinearMap) y = y
    rw [LinearIsometry.adjoint_comp_self]
    rfl
  rw [hi]

/-- Equality of the actual full retained bra outputs before the common
ordinary heterodyne density factor is applied. -/
theorem projection_measured_physicalRecovery (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (x : Space (ABModes n)) :
    physicalRecovery n K ρ e0
      (crossMap (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
        (crossMap (eveBra x) (eveBra x)
          (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (rankOneTC (canonicalVector n K (inputMarginal n K ρ))
              (canonicalVector n K (inputMarginal n K ρ)))))) =
      crossMap (eveBra x) (eveBra x) (physicalFlagged n K ρ) := by
  rw [projection_measured_canonical, finiteBra_physicalRecovery n K ρ hρ e0 he0,
    physicalFlagged_eq_include n K ρ hs, crossMap_eveBra_include]

/-- Exact pointwise intertwining for the accepted ordinary heterodyne field.
Acceptance remains subnormalized and both honest records are retained. -/
theorem projection_acceptedDensity_physicalRecovery (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (A : Set (Outcome n × Outcome n)) (z : Outcome n × Outcome n) :
    physicalRecoveryCLM n K ρ hρ hs e0 he0
      (copyProjectionCLM n K
        (acceptedDensity n A (physicalToEve n
          (rankOneHermitian (canonicalVector n K (inputMarginal n K ρ)))) z)) =
      acceptedDensity n A (ofPositive (physicalFlagged n K ρ)
        (physicalFlagged_positive n K ρ hρ hs)) z := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, rawDensity, map_smul]
    congr 1
    apply operator_injective
    have h := projection_measured_physicalRecovery n K ρ hρ hs e0 he0
      (opticalCoherent (recordAmplitude n z.1 z.2))
    exact congrArg (fun T => T.val) h
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, map_zero]

end CVQKD.SecondSimplification

import CVQKD.SecondSimplification.TraceNormCompleteness
import CVQKD.Channels.SourceConvergence

/-! Finite-ancillary contraction for the literal source cutoffs. Every channel
action here is the existing finite amplification; no infinite amplification,
dilation or source-replacement conclusion is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels
  CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.Energy
  CVQKD.VirtualSymmetry ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def finiteAncillaryMap (N : SchrodingerCPTP H G) (I : Type) [Fintype I] :
    HermitianTC (Blocks I H) →ₗ[ℝ] HermitianTC (Blocks I G) :=
  liftPositive (finiteAmplification N.map I) (N.completely_positive I)

theorem finiteAncillaryMap_positive (N : SchrodingerCPTP H G) (I : Type) [Fintype I]
    {T : HermitianTC (Blocks I H)} (hT : Positive T) :
    Positive (finiteAncillaryMap N I T) := N.completely_positive I (toTC T) hT

theorem finiteAncillaryMap_trace (N : SchrodingerCPTP H G) (I : Type) [Fintype I]
    (T : HermitianTC (Blocks I H)) : realTrace (finiteAncillaryMap N I T) = realTrace T :=
  congrArg Complex.re (N.finiteAmplification_trace I (toTC T))

theorem finiteAncillaryMap_norm_le (N : SchrodingerCPTP H G) (I : Type) [Fintype I]
    (T : HermitianTC (Blocks I H)) : ‖finiteAncillaryMap N I T‖ ≤ ‖T‖ := by
  simpa only [one_mul] using positiveMap_norm_le (finiteAncillaryMap N I)
    (fun _ h => finiteAncillaryMap_positive N I h) (show (0 : ℝ) ≤ 1 by norm_num)
    (fun T _ => by rw [finiteAncillaryMap_trace, one_mul]) T

def finiteAncillaryCLM (N : SchrodingerCPTP H G) (I : Type) [Fintype I] :
    HermitianTC (Blocks I H) →L[ℝ] HermitianTC (Blocks I G) :=
  (finiteAncillaryMap N I).mkContinuous 1 (fun T => by
    simpa only [one_mul] using finiteAncillaryMap_norm_le N I T)

/-- Entrywise finite amplification commutes with a change of finite ancillary
coordinates. This is algebra on the actual blocks, with arbitrary output space. -/
theorem finiteAmplification_localCross (N : SchrodingerCPTP H G)
    {I J : Type} [Fintype I] [Fintype J] (A B : Matrix J I ℂ)
    (T : TC (Blocks I H)) :
    finiteAmplification N.map J (localCross A B T) =
      localCross A B (finiteAmplification N.map I T) := by
  apply block_ext
  intro i j
  simp only [finiteAmplification_block, block_localCross, map_sum, map_smul]

def cutoffMatrix (n K L : ℕ) : Matrix (CutoffIndex (Fin n) K) (CutoffIndex (Fin n) L) ℂ :=
  fun a b => if a.val = b.val then 1 else 0

theorem lift_cutoffMatrix (n K L : ℕ) :
    liftMatrix (cutoffMatrix n K L) (F := G) =
      eveCutoffCoordinates K ∘L (eveCutoffInclude L).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro a
  change liftMatrix (cutoffMatrix n K L) v a = eveCutoffCoordinates K (eveCutoffInclude L v) a
  rw [liftMatrix_apply, eveCutoffCoordinates_apply, eveCutoffInclude_apply]
  simp only [cutoffMatrix]
  by_cases ha : a.val.degree ≤ L
  · rw [dif_pos ha, Finset.sum_eq_single (⟨a.val,ha⟩ : CutoffIndex (Fin n) L)]
    · simp only [ite_true, one_smul]
    · intro b _ hb
      have hab : a.val ≠ b.val := fun h => hb (Subtype.ext h.symm)
      simp only [if_neg hab, zero_smul]
    · simp
  · rw [dif_neg ha]
    apply Finset.sum_eq_zero
    intro b _
    have hab : a.val ≠ b.val := fun h => ha (h.symm ▸ b.property)
    simp only [if_neg hab, zero_smul]

theorem include_lift_cutoffMatrix (n K L : ℕ) (hLK : L ≤ K) :
    (eveCutoffInclude (M := Fin n) (E := G) K).toContinuousLinearMap ∘L
      liftMatrix (cutoffMatrix n K L) = (eveCutoffInclude L).toContinuousLinearMap := by
  rw [lift_cutoffMatrix]
  ext v d
  change evePhotonCutoff K (eveCutoffInclude L v) d = eveCutoffInclude L v d
  rw [evePhotonCutoff_apply]
  by_cases hd : d.degree ≤ K
  · rw [if_pos hd]
  · have hdl : ¬ d.degree ≤ L := fun h => hd (h.trans hLK)
    simp only [if_neg hd, eveCutoffInclude_apply, dif_neg hdl]

def finiteCutoffChannel (n L : ℕ) (N : SchrodingerCPTP H G) :
    HermitianTC (EveSpace (Occupation (Fin n)) H) →L[ℝ]
      HermitianTC (EveSpace (Occupation (Fin n)) G) :=
  (sandwichCLM (eveCutoffInclude L).toContinuousLinearMap).comp
    ((finiteAncillaryCLM N (CutoffIndex (Fin n) L)).comp (sandwichCLM (eveCutoffCoordinates L)))

set_option maxHeartbeats 800000 in
theorem finiteCutoffChannel_norm_le (n L : ℕ) (N : SchrodingerCPTP H G)
    (T : HermitianTC (EveSpace (Occupation (Fin n)) H)) :
    ‖finiteCutoffChannel n L N T‖ ≤ ‖T‖ := by
  change ‖sandwichMap (eveCutoffInclude (M := Fin n) (E := G) L).toContinuousLinearMap
    (finiteAncillaryMap N (CutoffIndex (Fin n) L)
      (sandwichMap (eveCutoffCoordinates (M := Fin n) (E := H) L) T))‖ ≤ _
  apply (sandwichMap_contraction _ (isometry_norm_le (eveCutoffInclude (M := Fin n) (E := G) L)) _).trans
  apply (finiteAncillaryMap_norm_le N _ _).trans
  apply sandwichMap_contraction
  rw [eveCutoffCoordinates, adjoint.norm_map]
  exact isometry_norm_le (eveCutoffInclude (M := Fin n) (E := H) L)

set_option maxHeartbeats 800000 in
/-- Both cutoffs are evaluated on a common finite ancillary space. -/
theorem finiteCutoffChannel_nested (n K L : ℕ) (hLK : L ≤ K)
    (N : SchrodingerCPTP H G) (T : HermitianTC (EveSpace (Occupation (Fin n)) H)) :
    finiteCutoffChannel n K N (sandwichMap (evePhotonCutoff L) T) =
      finiteCutoffChannel n L N T := by
  have hc : (eveCutoffCoordinates (M := Fin n) (E := H) K) ∘L evePhotonCutoff L =
      liftMatrix (cutoffMatrix n K L) ∘L eveCutoffCoordinates L := by
    rw [lift_cutoffMatrix, evePhotonCutoff, comp_assoc]
  apply operator_injective
  change (includeEve K (finiteAmplification N.map (CutoffIndex (Fin n) K)
    (crossMap (eveCutoffCoordinates K) (eveCutoffCoordinates K)
      (crossMap (evePhotonCutoff L) (evePhotonCutoff L) (toTC T))))).val =
    (includeEve L (finiteAmplification N.map (CutoffIndex (Fin n) L)
      (crossMap (eveCutoffCoordinates L) (eveCutoffCoordinates L) (toTC T)))).val
  rw [crossMap_comp, hc, ← crossMap_comp]
  change (includeEve K (finiteAmplification N.map (CutoffIndex (Fin n) K)
    (localCross (cutoffMatrix n K L) (cutoffMatrix n K L)
      (crossMap (eveCutoffCoordinates L) (eveCutoffCoordinates L) (toTC T))))).val = _
  rw [finiteAmplification_localCross, includeEve, localCross, crossMap_comp,
    include_lift_cutoffMatrix n K L hLK]
  rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem finiteCutoffChannel_source (n L : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    finiteCutoffChannel n L N (rankOneHermitian (source n p)) = finiteSourceState n p N L := by
  apply operator_injective
  change (includeEve L (finiteAmplification N.map (CutoffIndex (Fin n) L)
    (crossMap (eveCutoffCoordinates L) (eveCutoffCoordinates L)
      (rankOneTC (source n p) (source n p))))).val = (finiteSourceOutput n p N L).val
  rw [crossMap_rankOne]
  rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem finiteSourceState_pair_bound (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L M : ℕ) :
    ‖finiteSourceState n p N L - finiteSourceState n p N M‖ ≤
      ‖rankOneHermitian (evePhotonCutoff L (source n p)) -
        rankOneHermitian (evePhotonCutoff M (source n p))‖ := by
  have hL : finiteCutoffChannel n (max L M) N
      (rankOneHermitian (evePhotonCutoff L (source n p))) = finiteSourceState n p N L := by
    rw [← sandwichMap_rankOneHermitian, finiteCutoffChannel_nested n _ L (le_max_left _ _),
      finiteCutoffChannel_source]
  have hM : finiteCutoffChannel n (max L M) N
      (rankOneHermitian (evePhotonCutoff M (source n p))) = finiteSourceState n p N M := by
    rw [← sandwichMap_rankOneHermitian, finiteCutoffChannel_nested n _ M (le_max_right _ _),
      finiteCutoffChannel_source]
  rw [← hL, ← hM, ← map_sub]
  exact finiteCutoffChannel_norm_le n _ N _

end CVQKD.SecondSimplification

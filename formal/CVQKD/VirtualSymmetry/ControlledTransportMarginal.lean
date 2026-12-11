import CVQKD.VirtualSymmetry.ControlledTransport
import CVQKD.VirtualSymmetry.GaussianTransport

/-! The genuine continuous X marginal after controlled flag transport.
The proof changes both honest records on each flag, transports the operator
order through positive finite-input maps, and uses isotropy of the Gaussian
reference. Individual reference blocks are never normalized. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

def controlledBranchField (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (f : Outcome n × Outcome n → FiniteReference (I := I)) (j : J)
    (z : Outcome n × Outcome n) : HermitianTC E :=
  controlledBranch Φ j (f (recordAction n (U j) z))

omit [DecidableEq I] [SeparableSpace E] in
theorem controlledBranchField_integrable (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hf : Integrable f (volume.prod volume)) (j : J) :
    Integrable (controlledBranchField n U Φ f j) (volume.prod volume) :=
  (controlledBranch Φ j).integrable_comp
    ((recordAction_measurePreserving n (U j)).integrable_comp_of_integrable hf)

omit [DecidableEq I] [SeparableSpace E] in
theorem controlledBranchField_positive (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hp : ∀ᵐ z ∂volume.prod volume, Positive (f z)) (j : J) :
    ∀ᵐ z ∂volume.prod volume, Positive (controlledBranchField n U Φ f j z) :=
  ((recordAction_measurePreserving n (U j)).quasiMeasurePreserving.ae hp).mono
    (fun _ h => controlledBranch_positive Φ hΦ j h)

/-- Exact branch marginal: changing X leaves only the transformed Y record
inside the complete finite-source integral. -/
theorem controlledBranchField_marginal (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (f : Outcome n × Outcome n → FiniteReference (I := I)) (j : J) (y : Outcome n)
    (hi : Integrable (fun x => f (x, outcomeAction n (U j) y)) volume)
    (hp : ∀ᵐ x ∂volume, Positive (f (x, outcomeAction n (U j) y))) :
    densityIntegral (fun x => controlledBranchField n U Φ f j (x,y)) volume =
      controlledBranch Φ j (∫ x, f (x, outcomeAction n (U j) y) ∂volume) := by
  change densityIntegral (fun x => (fun z => controlledBranch Φ j (f z))
    (recordAction n (U j) (x,y))) volume = _
  exact (densityIntegral_recordAction_first (E := E) n (U j)
    (fun z => controlledBranch Φ j (f z)) y).trans
      (densityIntegral_comp (controlledBranch Φ j) hi
        (hp.mono fun _ h => controlledBranch_positive Φ hΦ j h))

set_option maxHeartbeats 800000 in
/-- Operator-order transport for the actual X marginal. The reference may
have arbitrary component-correlated flag blocks; only its Y invariance is used. -/
theorem controlledImage_marginal_le (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (hc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {w : Outcome n × Outcome n → FiniteReference (I := I)}
    (hw : Integrable w (volume.prod volume)) (hp : ∀ᵐ z ∂volume.prod volume, Positive (w z))
    (r : Outcome n → FiniteReference (I := I))
    (hr : ∀ j y, r (outcomeAction n (U j) y) = r y) (d : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (∫ x, w (x,y) ∂volume) ≤ d • operator (r y)) :
    ∀ᵐ y ∂volume, operator (densityIntegral (fun x => controlledImage n U Φ w (x,y)) volume) ≤
      d • operator (discardedMap Φ (r y)) := by
  have hpbase : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, Positive (w (x,y)) :=
    Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have hbase : ∀ᵐ y ∂volume,
      Integrable (fun x => w (x,y)) volume ∧
      (∀ᵐ x ∂volume, Positive (w (x,y))) ∧
      operator (∫ x, w (x,y) ∂volume) ≤ d • operator (r y) := by
    filter_upwards [hw.prod_left_ae, hpbase, hd] with y hy hpy hdy
    exact ⟨hy, hpy, hdy⟩
  have hrot := ae_all_iff.mpr (fun j : J =>
    (outcomeAction_measurePreserving n (U j)).quasiMeasurePreserving.ae hbase)
  have hbi : ∀ j : J, ∀ᵐ y ∂volume,
      Integrable (fun x => controlledBranchField n U Φ w j (x,y)) volume :=
    fun j => (controlledBranchField_integrable n U Φ hw j).prod_left_ae
  have hbp : ∀ j : J, ∀ᵐ y ∂volume,
      ∀ᵐ x ∂volume, Positive (controlledBranchField n U Φ w j (x,y)) := fun j =>
    Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae
      (controlledBranchField_positive n U Φ hΦ hp j))
  filter_upwards [hrot, ae_all_iff.mpr hbi, ae_all_iff.mpr hbp] with y hy hiy hpy
  have hsum : densityIntegral (fun x => controlledImage n U Φ w (x,y)) volume =
      ∑ j, densityIntegral (fun x => controlledBranchField n U Φ w j (x,y)) volume := by
    simp_rw [controlledImage_eq_sum]
    exact densityIntegral_finset_sum Finset.univ
      (fun j x => controlledBranchField n U Φ w j (x,y)) (fun j _ => hiy j) (fun j _ => hpy j)
  rw [hsum, _root_.map_sum]
  calc
    _ ≤ ∑ j, d • operator (controlledBranch Φ j (r y)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [controlledBranchField_marginal n U Φ hΦ w j y (hy j).1 (hy j).2.1]
      have ho : operator (∫ x, w (x, outcomeAction n (U j) y) ∂volume) ≤
          operator (d • r (outcomeAction n (U j) y)) := by
        simpa only [map_smul] using (hy j).2.2
      have hmap := positiveMap_operator_mono (controlledBranch Φ j).toLinearMap
        (fun _ h => controlledBranch_positive Φ hΦ j h) ho
      simpa only [coe_coe, map_smul, hr j y] using hmap
    _ = _ := by
      rw [← Finset.smul_sum, ← _root_.map_sum, sum_controlledBranch Φ hc]

/-- The final actual Gaussian mixture uses the whole recovered-and-discarded
component operator. No prescribed probabilities are assigned to its flag blocks. -/
theorem controlledImage_gaussian_marginal_le {L : Type*} [MeasurableSpace L]
    {μ : Measure L} [IsProbabilityMeasure μ] (n : ℕ) (U : J → ModeUnitary n)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (hc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {w : Outcome n × Outcome n → FiniteReference (I := I)}
    (hw : Integrable w (volume.prod volume)) (hp : ∀ᵐ z ∂volume.prod volume, Positive (w z))
    (d : ℝ) (hd : ∀ᵐ y ∂volume, operator (∫ x, w (x,y) ∂volume) ≤
      d • operator (finiteGaussianReference n s σ μ y)) :
    ∀ᵐ y ∂volume, operator (densityIntegral (fun x => controlledImage n U Φ w (x,y)) volume) ≤
      d • operator (transportedGaussianReference n s σ μ (discardedMap Φ) y) := by
  have h := controlledImage_marginal_le n U Φ hΦ hc hw hp
    (finiteGaussianReference n s σ μ) (fun j y => finiteGaussianReference_invariant n s σ μ (U j) y) d hd
  filter_upwards [h, transportedGaussianReference_eq_ae n hs hs0 hσ hσ0 hσ1
    (discardedMap Φ) (fun _ h => discardedMap_positive Φ hΦ h)] with y hy hry
  rwa [hry]

end CVQKD.VirtualSymmetry

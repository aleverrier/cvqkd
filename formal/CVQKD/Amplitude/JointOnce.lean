import CVQKD.Security.ProtocolJoint

/-! Direct good/bad accounting for the actual two-key state. The split is
by equality of the actual raw strings, before the common public hash. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [Fintype K] [DecidableEq Z] in
theorem pairHash_add (h : Z → K) (ρ σ : Z × Z → HermitianTC E) :
    pairHash h (ρ + σ) = pairHash h ρ + pairHash h σ := by
  funext ab
  simp only [pairHash, pushforward, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro zz _
  split_ifs <;> simp

omit [Fintype K] in
theorem pairHash_copyKey (h : Z → K) (ω : Z → HermitianTC E) :
    pairHash h (copyKey ω) = copyKey (pushforward h ω) := by
  funext ab
  change (∑ zz : Z × Z, if (h zz.1, h zz.2) = ab then
    (if zz.1 = zz.2 then ω zz.2 else 0) else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have ht (z : Z) : (∑ a, if (h a, h z) = ab then
      (if a = z then ω z else 0) else 0) = if (h z, h z) = ab then ω z else 0 := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro a _ haz
      simp [haz]
    · simp
  simp_rw [ht]
  rcases ab with ⟨a,b⟩
  by_cases hab : a = b
  · subst a
    simp [copyKey, pushforward]
  · simp [copyKey, hab, show ∀ z, ¬(h z = a ∧ h z = b) by
      intro z ⟨ha,hb⟩; exact hab (ha.symm.trans hb)]

omit [CompleteSpace E] in
theorem bobMarginal_copyKey (ω : K → HermitianTC E) : bobMarginal (copyKey ω) = ω := by
  funext b
  simp [bobMarginal, copyKey]

theorem correlatedIdeal_add (ρ σ : K × K → HermitianTC E) :
    correlatedIdeal (ρ + σ) = correlatedIdeal ρ + correlatedIdeal σ := by
  funext ⟨a,b⟩
  simp only [correlatedIdeal_apply, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  split_ifs <;> simp

omit [DecidableEq K] in
theorem diagonalAssembly_add_field (ρ σ : K → HermitianTC E) :
    diagonalAssembly (ρ + σ) = diagonalAssembly ρ + diagonalAssembly σ := by
  simpa only [diagonalAssemblyCLM_apply] using
    (diagonalAssemblyCLM (J := K) (E := E)).map_add ρ σ

/-- Positive bad blocks cost at most their total subnormalised mass. The
idealisation retains their own full marginal and is linear in those blocks. -/
theorem joint_distance_le_mass [Nonempty K] (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) :
    (1 / 2 : ℝ) * ‖diagonalAssembly ρ - diagonalAssembly (correlatedIdeal ρ)‖ ≤
      ∑ ab, realTrace (ρ ab) := by
  have hnorm : ‖diagonalAssembly ρ‖ = ∑ ab, realTrace (ρ ab) := by
    rw [diagonalAssembly_norm]
    exact Finset.sum_congr rfl (fun ab _ => (hρ ab).traceNorm_eq)
  have hi : ‖diagonalAssembly (correlatedIdeal ρ)‖ ≤ ‖diagonalAssembly ρ‖ := by
    rw [correlatedIdeal, copyKey_norm, diagonalAssembly_norm, diagonalAssembly_norm]
    apply (uniformKey_blockNorm_le (bobMarginal ρ)).trans
    change (∑ b, ‖∑ a, ρ (a,b)‖) ≤ ∑ ab, ‖ρ ab‖
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_le_sum (fun b _ => norm_sum_le _ _)
  have ht := norm_sub_le (diagonalAssembly ρ) (diagonalAssembly (correlatedIdeal ρ))
  linarith

/-- The raw-good branch is extracted first; the entire positive raw-bad
branch is charged exactly once, including hash collisions on unequal strings. -/
theorem joint_pairHash_distance_good_bad [Nonempty K] (h : Z → K)
    (ρ : Z × Z → HermitianTC E) (hρ : ∀ zz, Positive (ρ zz)) :
    (1 / 2 : ℝ) * ‖diagonalAssembly (pairHash h ρ) -
      diagonalAssembly (correlatedIdeal (pairHash h ρ))‖ ≤
      keyDefect (pushforward h (fun z => ρ (z,z))) + mismatchMass ρ := by
  let g := copyKey (fun z => ρ (z,z))
  let b : Z × Z → HermitianTC E := fun zz => if zz.1 = zz.2 then 0 else ρ zz
  have hp : ∀ zz, Positive (b zz) := by
    intro zz
    dsimp [b]
    split_ifs
    · exact positive_zero
    · exact hρ zz
  have he : ρ = g + b := by
    funext ⟨a,z⟩
    by_cases haz : a = z <;> simp [g, b, copyKey, haz]
  have hs : (∑ ab, realTrace (pairHash h b ab)) = mismatchMass ρ := by
    rw [← map_sum, pairHash, sum_pushforward, map_sum, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [b, apply_ite realTrace, map_zero, mismatchMass]
  have hg : (1 / 2 : ℝ) * ‖diagonalAssembly (pairHash h g) -
      diagonalAssembly (correlatedIdeal (pairHash h g))‖ =
        keyDefect (pushforward h (fun z => ρ (z,z))) := by
    rw [show pairHash h g = copyKey (pushforward h (fun z => ρ (z,z))) from
      pairHash_copyKey h _, correlatedIdeal, bobMarginal_copyKey,
      copyKey_distance, keyDefect_eq_distance]
  have hb := joint_distance_le_mass (pairHash h b) (pairHash_positive h b hp)
  rw [hs] at hb
  have he' : diagonalAssembly (pairHash h ρ) -
      diagonalAssembly (correlatedIdeal (pairHash h ρ)) =
      (diagonalAssembly (pairHash h g) - diagonalAssembly (correlatedIdeal (pairHash h g))) +
      (diagonalAssembly (pairHash h b) - diagonalAssembly (correlatedIdeal (pairHash h b))) := by
    rw [he, pairHash_add, correlatedIdeal_add]
    simp only [diagonalAssembly_add_field]
    abel
  rw [he']
  have ht := norm_add_le
    (diagonalAssembly (pairHash h g) - diagonalAssembly (correlatedIdeal (pairHash h g)))
    (diagonalAssembly (pairHash h b) - diagonalAssembly (correlatedIdeal (pairHash h b)))
  linarith

/-- Independent public hashing with the actual total retained marginal. -/
theorem publicJoint_distance_good_bad [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) (hρ : ∀ zz, Positive (ρ zz)) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      secrecyDefect p h (fun z => ρ (z,z)) + mismatchMass ρ := by
  rw [publicJoint_distance_formula p hp]
  calc
    _ ≤ ∑ f, p f * (keyDefect (pushforward (h f) (fun z => ρ (z,z))) + mismatchMass ρ) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left
        (joint_pairHash_distance_good_bad (h f) ρ hρ) (hp.1 f))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul,
        secrecyDefect]

end CVQKD.Security

namespace CVQKD.Parallel.Reconciliation.ReconciliationProtocol
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

omit [SeparableSpace E] in
/-- Actual raw-equality blocks are exactly the existing good classical kernel;
the identity applies to the real field and to the same filtered witness. -/
theorem decodedBlocks_diagonal (w : Records n → HermitianTC E) (z : RawTargets n) :
    P.decodedBlocks w (z,z) = diagonalAssembly (fun Q =>
      P.goodKernel.mapDensity w (recordMeasure n) (z,Q)) := by
  unfold decodedBlocks
  congr 1
  funext Q
  apply densityIntegral_congr_ae
  apply Eventually.of_forall
  intro xy
  change P.decodedKernel.weight (z,(z,Q)) xy • w xy = P.goodKernel.weight (z,Q) xy • w xy
  congr 1
  have h := P.acceptedKernel_weight_partition (z,Q) xy
  rw [P.badKernel_eq_guess_mask] at h
  change (if P.guess z xy = some z then P.acceptedKernel.weight (z,Q) xy else 0) = _
  by_cases hg : P.guess z xy = some z
  · simpa only [hg, if_true, add_zero] using h
  · simp only [hg, if_false] at h ⊢
    linarith

end CVQKD.Parallel.Reconciliation.ReconciliationProtocol

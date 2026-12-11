import CVQKD.Batched.Protocol

/-! Lemma N.3 on arbitrary positive subnormalised full-record inputs.
The finite pair law is derived from the optical density and the fixed decoder.
Its verification-seed factorisation is before acceptance, never conditional on it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

def targetProbability (_P : KernelProtocol n m r q V) (_z : RawTargets n) : ℝ :=
  ((2 : ℝ) ^ (2*n))⁻¹

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem targetProbability_nonneg (z : RawTargets n) : 0 ≤ targetProbability P z := by
  unfold targetProbability
  positivity

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem targetProbability_sum : ∑ z, targetProbability P z = 1 := by
  simp only [targetProbability, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [rawTargets_card n P.divisible]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- The actual pre-verification pair (Z,D) on Bob's passing branch. Initial
abort has no candidate; its omitted mass is not a conditional normalisation. -/
def candidateKernel : FiniteClassicalKernel (Records n) (RawTargets n × Option (RawTargets n)) :=
  randomizedSelectionKernel (targetProbability P) (targetProbability_nonneg P)
    (targetProbability_sum P) (fun z xy => (z, P.guess z xy))
    (fun z => measurable_const.prodMk (P.measurable_guess z))
    (fun _ => {xy | P.bobAccept xy.2}) (fun _ => P.measurableSet_bobAccept.preimage measurable_snd)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem candidateKernel_weight (z : RawTargets n) (d : Option (RawTargets n)) (xy : Records n) :
    (candidateKernel P).weight (z,d) xy =
      if P.bobAccept xy.2 ∧ P.guess z xy = d then targetProbability P z else 0 := by
  simp only [candidateKernel, randomizedSelectionKernel, Set.mem_ofPred_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single z]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- Actual seed-first generation: sample the fresh target and V independently
after Bob's test, then evaluate the fixed decoder, which does not receive V. -/
def jointCandidateKernel : FiniteClassicalKernel (Records n)
    ((RawTargets n × Option (RawTargets n)) × V) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a xy => ((a.1, P.guess a.1 xy),a.2))
    (fun a => (measurable_const.prodMk (P.measurable_guess a.1)).prodMk measurable_const)
    (fun _ => {xy | P.bobAccept xy.2}) (fun _ => P.measurableSet_bobAccept.preimage measurable_snd)

theorem jointCandidateKernel_weight (z : RawTargets n) (d : Option (RawTargets n))
    (v : V) (xy : Records n) :
    (jointCandidateKernel P).weight ((z,d),v) xy =
      P.seedProbability v * (candidateKernel P).weight (z,d) xy := by
  simp only [jointCandidateKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (z,v)]
  · rw [candidateKernel_weight]
    simp only [Prod.mk.injEq, true_and, and_true, KernelProtocol.jointSeedProbability]
    by_cases h : P.bobAccept xy.2 ∧ P.guess z xy = d <;>
      simp [h, targetProbability, mul_comm]
  · intro a _ ha
    apply if_neg
    rintro ⟨_,he⟩
    apply ha
    exact Prod.ext (congrArg (fun b => b.1.1) he) (congrArg (fun b : (RawTargets n × Option (RawTargets n)) × V => b.2) he)
  · simp

def wrongFactor (i : RawTargets n × Option (RawTargets n)) : ℝ :=
  match i.2 with
  | none => 0
  | some d => if d = i.1 then 0 else 1

def collisionChance (i : RawTargets n × Option (RawTargets n)) : ℝ :=
  match i.2 with
  | none => 0
  | some d => if d = i.1 then 0 else
      ∑ v, if P.verification v d = P.verification v i.1 then P.seedProbability v else 0

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem collisionChance_le (i : RawTargets n × Option (RawTargets n)) :
    collisionChance P i ≤ (2 : ℝ)^(-(r : ℤ)) * wrongFactor i := by
  rcases i with ⟨z, _ | d⟩
  · simp [collisionChance, wrongFactor]
  · by_cases hd : d = z
    · simp [collisionChance, wrongFactor, hd]
    · simpa [collisionChance, wrongFactor, hd] using P.twoUniversal d z hd

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- A weighted version of the literal randomised-selection identity. -/
theorem candidateKernel_weighted_total (c : RawTargets n × Option (RawTargets n) → ℝ)
    (xy : Records n) :
    (∑ i, c i * (candidateKernel P).weight i xy) =
      ∑ z, if P.bobAccept xy.2 then c (z,P.guess z xy) * targetProbability P z else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  simp only [candidateKernel_weight]
  by_cases hb : P.bobAccept xy.2 <;> simp [hb, mul_ite]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem bad_target_weight_le_collision (z : RawTargets n) (xy : Records n) :
    (∑ v, if P.accepted z v xy ∧ P.guess z xy ≠ some z then
      P.jointSeedProbability (z,v) else 0) ≤
      if P.bobAccept xy.2 then collisionChance P (z,P.guess z xy) * targetProbability P z else 0 := by
  by_cases hb : P.bobAccept xy.2
  · rw [if_pos hb]
    cases hg : P.guess z xy with
    | none =>
        have ha (v : V) : ¬ P.accepted z v xy := by
          rintro ⟨_,d,hd,_,_⟩
          rw [hg] at hd
          cases hd
        simp [ha, collisionChance]
    | some d =>
        by_cases hd : d = z
        · subst d
          simp [collisionChance]
        · simp only [collisionChance, hd, ite_false, Finset.sum_mul, ite_mul, zero_mul]
          apply Finset.sum_le_sum
          intro v _
          by_cases ha : P.accepted z v xy
          · have haccept := ha
            obtain ⟨_,d',hg',hv,_⟩ := ha
            have he : d' = d := Option.some.inj (hg'.symm.trans hg)
            subst d'
            simp [haccept, hv, hd, KernelProtocol.jointSeedProbability, targetProbability, mul_comm]
          · simp only [ha, false_and, ite_false]
            split_ifs
            · exact mul_nonneg (P.seed_nonneg v) (targetProbability_nonneg P z)
            · exact le_rfl
  · have ha (v : V) : ¬ P.accepted z v xy := fun h => hb h.1
    simp [hb, ha]

/-- Restrict the NEW accepted batched kernel to a wrong decoded word.
This is solely an analytical subchannel, with no extra public label. -/
def badKernel : FiniteClassicalKernel (Records n) (RawTargets n × Batch P) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => output P a.1 a.2)
    (fun a => measurable_output P a.1 a.2)
    (fun a => {xy | P.accepted a.1 a.2 xy ∧ P.guess a.1 xy ≠ some a.1})
    (fun a => (P.measurableSet_accepted a.1 a.2).inter
      (((measurableSet_singleton (some a.1)).preimage (P.measurable_guess a.1)).compl))

theorem badKernel_total_le_collision (xy : Records n) :
    (∑ i, (badKernel P).weight i xy) ≤
      ∑ i, collisionChance P i * (candidateKernel P).weight i xy := by
  rw [candidateKernel_weighted_total]
  simp only [badKernel, randomizedSelectionKernel_total_weight,
    Set.mem_ofPred_eq, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro z _
  convert! bad_target_weight_le_collision P z xy using 1
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- Finite subprobability weights obtained from the actual original optical
records and actual Eve trace, not a supplied independent classical model. -/
def pairProbability (w : Records n → HermitianTC E)
    (i : RawTargets n × Option (RawTargets n)) : ℝ :=
  realTrace ((candidateKernel P).mapDensity w (recordMeasure n) i)

def jointPairProbability (w : Records n → HermitianTC E)
    (i : RawTargets n × Option (RawTargets n)) (v : V) : ℝ :=
  realTrace ((jointCandidateKernel P).mapDensity w (recordMeasure n) (i,v))

theorem jointPairProbability_factor {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (i : RawTargets n × Option (RawTargets n)) (v : V) :
    jointPairProbability P w i v = pairProbability P w i * P.seedProbability v := by
  unfold jointPairProbability pairProbability FiniteClassicalKernel.mapDensity
  have he : selectedDensity ((jointCandidateKernel P).weight (i,v)) w =
      fun xy => P.seedProbability v • selectedDensity ((candidateKernel P).weight i) w xy := by
    rcases i with ⟨z,d⟩
    funext xy
    simp only [selectedDensity, jointCandidateKernel_weight, mul_smul]
  rw [he, densityIntegral_smul ((candidateKernel P).integrable_weighted hi i)
    (selectedDensity_positive (Eventually.of_forall ((candidateKernel P).nonneg i)) hp)
    (P.seed_nonneg v)]
  simp only [map_smul, smul_eq_mul, mul_comm]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem pairProbability_nonneg {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (i : RawTargets n × Option (RawTargets n)) : 0 ≤ pairProbability P w i :=
  ((candidateKernel P).mapDensity_positive hi hp i).trace_nonneg

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem pairProbability_sum_le {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    (∑ i, pairProbability P w i) ≤ 1 :=
  ((candidateKernel P).mapDensity_trace_le hi hp).trans hm

/-- D is absent at initial abort; on Bob's passing branch this is exactly the
unconditional probability of a present but wrong decoded candidate. -/
def wrongCandidateMass (w : Records n → HermitianTC E) : ℝ :=
  ∑ i, pairProbability P w i * wrongFactor i

def collisionMass (w : Records n → HermitianTC E) : ℝ :=
  ∑ i, pairProbability P w i * collisionChance P i

/-- Analytical restriction only. This label is never an output register. -/
def badAcceptedMass (w : Records n → HermitianTC E) : ℝ :=
  ∑ i, realTrace ((badKernel P).mapDensity w (recordMeasure n) i)

theorem weighted_trace_integrable {I : Type*} [Fintype I]
    (L : FiniteClassicalKernel (Records n) I) (c : I → ℝ)
    {w : Records n → HermitianTC E} (hi : Integrable w (recordMeasure n)) :
    Integrable (fun xy => (∑ i, c i * L.weight i xy) * realTrace (w xy)) (recordMeasure n) := by
  have h (i : I) : Integrable (fun xy => c i * realTrace (selectedDensity (L.weight i) w xy)) (recordMeasure n) :=
    (traceCLM.integrable_comp (L.integrable_weighted hi i)).const_mul (c i)
  simpa only [selectedDensity, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc] using
    (integrable_finsetSum Finset.univ (fun i _ => h i))

/-- Equation N.7: discard the statistical tests, retaining only the necessary
fixed-pair verification collision. The input is an arbitrary optical/Eve law. -/
theorem badAcceptedMass_le_collisionMass {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    badAcceptedMass P w ≤ collisionMass P w := by
  have hr := FiniteClassicalKernel.weighted_mapDensity_trace (candidateKernel P)
    (collisionChance P) hi hp
  have he : collisionMass P w = ∑ i, collisionChance P i *
      realTrace ((candidateKernel P).mapDensity w (recordMeasure n) i) := by
    simp only [collisionMass, pairProbability, mul_comm]
  rw [he, hr, badAcceptedMass, FiniteClassicalKernel.mapDensity_trace_eq _ hi hp]
  apply integral_mono_ae
    (by simpa only [one_mul] using weighted_trace_integrable (badKernel P) (fun _ => 1) hi)
    (weighted_trace_integrable (candidateKernel P) (collisionChance P) hi)
  filter_upwards [hp] with xy hxy
  exact mul_le_mul_of_nonneg_right (badKernel_total_le_collision P xy) hxy.trace_nonneg

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem collisionMass_le_wrongCandidateMass {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    collisionMass P w ≤ (2 : ℝ)^(-(r : ℤ)) * wrongCandidateMass P w := by
  unfold collisionMass wrongCandidateMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ pairProbability P w i * ((2 : ℝ)^(-(r : ℤ)) * wrongFactor i) :=
      mul_le_mul_of_nonneg_left (collisionChance_le P i) (pairProbability_nonneg P hi hp i)
    _ = _ := by ring

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem wrongCandidateMass_le_one {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) : wrongCandidateMass P w ≤ 1 := by
  apply le_trans _ (pairProbability_sum_le P hi hp hm)
  apply Finset.sum_le_sum
  intro i _
  have hw : wrongFactor i ≤ 1 := by
    rcases i with ⟨z,_ | d⟩ <;> simp [wrongFactor]
    split_ifs <;> norm_num
  exact mul_le_of_le_one_right (pairProbability_nonneg P hi hp i) hw

/-- Lemma N.3, both inequalities, for every permitted subnormalised input. -/
theorem verification_bad_acceptance_strong {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    badAcceptedMass P w ≤ (2 : ℝ)^(-(r : ℤ)) * wrongCandidateMass P w ∧
      (2 : ℝ)^(-(r : ℤ)) * wrongCandidateMass P w ≤ (2 : ℝ)^(-(r : ℤ)) := by
  constructor
  · exact (badAcceptedMass_le_collisionMass P hi hp).trans
      (collisionMass_le_wrongCandidateMass P hi hp)
  · exact (mul_le_mul_of_nonneg_left (wrongCandidateMass_le_one P hi hp hm)
      (by positivity)).trans_eq (mul_one _)

end CVQKD.Batched

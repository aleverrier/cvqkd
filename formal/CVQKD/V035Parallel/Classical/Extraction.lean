import CVQKD.Security.ClassicalProducts
import CVQKD.Parallel.Extraction.Composition

/-! The v0.35 good/bad joint-key argument.  All norms are the existing
Hermitian trace norms. The accepted state remains subnormalised, and the
ideal always has its actual public/Eve marginal. No optical premise is used
in these general classical processing theorems. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical ComplexOrder
namespace CVQKD.V035Parallel.Classical
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD.Parallel.Extraction CVQKD.Security

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def jointDefect (ρ : K × K → HermitianTC E) : ℝ :=
  (1 / 2 : ℝ) * blockNorm (fun ab => ρ ab - correlatedIdeal ρ ab)

theorem jointDefect_eq_distance (ρ : K × K → HermitianTC E) :
    jointDefect ρ = (1 / 2 : ℝ) *
      ‖diagonalAssembly ρ - diagonalAssembly (correlatedIdeal ρ)‖ := by
  simp only [jointDefect, ← diagonalAssembly_sub, diagonalAssembly_norm, blockNorm]

theorem correlatedIdeal_sub (ρ σ : K × K → HermitianTC E) :
    correlatedIdeal (fun ab => ρ ab - σ ab) =
      fun ab => correlatedIdeal ρ ab - correlatedIdeal σ ab := by
  funext ab
  rcases ab with ⟨a,b⟩
  simp only [correlatedIdeal_apply, Finset.sum_sub_distrib, smul_sub]
  split_ifs <;> simp

/-- Replacing both keys by a uniform matching pair contracts trace norm.
This proof retains every block of the original marginal. -/
theorem correlatedIdeal_blockNorm_le (ρ : K × K → HermitianTC E) :
    blockNorm (correlatedIdeal ρ) ≤ blockNorm ρ := by
  have hcopy := copyKey_norm (uniformKey (bobMarginal ρ))
  simp only [diagonalAssembly_norm] at hcopy
  change blockNorm (correlatedIdeal ρ) = blockNorm (uniformKey (bobMarginal ρ)) at hcopy
  rw [hcopy, uniformKey_blockNorm]
  have he : (∑ b, bobMarginal ρ b) = ∑ ab, ρ ab := by
    simp only [bobMarginal, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [he]
  exact norm_sum_le _ _

/-- Changing a joint raw state costs its UNHALVED distance in final secrecy. -/
theorem jointDefect_approximation (ρ σ : K × K → HermitianTC E) :
    jointDefect ρ ≤ jointDefect σ + blockNorm (fun ab => ρ ab - σ ab) := by
  have h := blockNorm_le_insert
    (fun ab => ρ ab - correlatedIdeal ρ ab)
    (fun ab => σ ab - correlatedIdeal σ ab)
  have he : (fun ab => (ρ ab - correlatedIdeal ρ ab) -
      (σ ab - correlatedIdeal σ ab)) =
      fun ab => (ρ ab - σ ab) - correlatedIdeal (fun ab => ρ ab - σ ab) ab := by
    rw [correlatedIdeal_sub]
    funext ab
    module
  rw [he] at h
  have ht := blockNorm_sub_le (fun ab => ρ ab - σ ab)
    (correlatedIdeal (fun ab => ρ ab - σ ab))
  have hc := correlatedIdeal_blockNorm_le (fun ab => ρ ab - σ ab)
  unfold jointDefect
  linarith

/-- A matching pair has exactly the single-key secrecy defect. -/
theorem jointDefect_copyKey (ω : K → HermitianTC E) :
    jointDefect (copyKey ω) = keyDefect ω := by
  have hm : bobMarginal (copyKey ω) = ω := by
    funext b
    simp [bobMarginal, copyKey]
  rw [jointDefect_eq_distance, correlatedIdeal, hm, copyKey_distance,
    ← keyDefect_eq_distance]

/-- The common PA hash on a matching raw pair copies precisely its hashed word. -/
theorem pairHash_copyKey (h : Z → K) (ω : Z → HermitianTC E) :
    pairHash h (copyKey ω) = copyKey (pushforward h ω) := by
  funext ab
  unfold pairHash pushforward
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have he (z : Z) : (∑ a, if (h a, h z) = ab then copyKey ω (a,z) else 0) =
      if (h z, h z) = ab then ω z else 0 := by
    simp only [copyKey]
    calc
      _ = ∑ a, if a = z then (if (h z, h z) = ab then ω z else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = z <;> simp [ha]
      _ = _ := by simp
  simp_rw [he]
  rcases ab with ⟨a,b⟩
  by_cases hab : a = b
  · subst a
    simp [copyKey]
  · have hh (z : Z) : ¬(h z = a ∧ h z = b) := by
      rintro ⟨ha,hb⟩
      exact hab (ha.symm.trans hb)
    simp [Prod.mk.injEq, hh, copyKey, hab]

/-- Sharp joint-key processing: discarding the bad branch costs its mass once.
The remaining input is the matching good branch, not a copied version of the
entire accepted state. -/
theorem publicJoint_good_bound (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) (good : Z → HermitianTC E)
    (εbad : ℝ) (hbad : blockNorm (fun zz => ρ zz - copyKey good zz) ≤ εbad) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      secrecyDefect p h good + εbad := by
  rw [publicJoint_distance_formula p hp]
  have hf (f : F) : jointDefect (pairHash (h f) ρ) ≤
      keyDefect (pushforward (h f) good) + εbad := by
    have ha := jointDefect_approximation (pairHash (h f) ρ)
      (pairHash (h f) (copyKey good))
    rw [pairHash_copyKey, jointDefect_copyKey] at ha
    have hc := pushforward_blockNorm_le (fun zz : Z × Z => (h f zz.1, h f zz.2))
      (fun zz => ρ zz - copyKey good zz)
    rw [pushforward_sub] at hc
    change blockNorm (fun ab => pairHash (h f) ρ ab - pairHash (h f) (copyKey good) ab) ≤ _ at hc
    rw [pairHash_copyKey] at hc
    exact ha.trans (add_le_add le_rfl (hc.trans hbad))
  calc
    _ = ∑ f, p f * jointDefect (pairHash (h f) ρ) := by
      simp_rw [jointDefect_eq_distance]
    _ ≤ ∑ f, p f * (keyDefect (pushforward (h f) good) + εbad) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hf f) (hp.1 f))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul,
        secrecyDefect]

/-- Operator-domination PA with a subnormalised reference: no reference or
accepted branch is rescaled to mass one. -/
theorem subnormalized_reference_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (W : Z → HermitianTC E) (σ : HermitianTC E) (a : ℝ)
    (hW : ∀ z, Positive (W z)) (hσ : Positive σ) (hσtr : realTrace σ ≤ 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • σ - W z))
    (hmass : (∑ z, realTrace (W z)) ≤ 1) :
    secrecyDefect p h W ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * a) := by
  have hmain := operator_leftover_hashing p hp h hh W (a • σ) hW (hσ.smul ha) hdom
  have hm0 : 0 ≤ ∑ z, realTrace (W z) :=
    Finset.sum_nonneg (fun z _ => (hW z).trace_nonneg)
  have hs : realTrace (a • σ) ≤ a := by
    rw [map_smul, smul_eq_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hσtr ha
  have hc : (Fintype.card K : ℝ) * realTrace (a • σ) * ∑ z, realTrace (W z) ≤
      (Fintype.card K : ℝ) * a := by
    calc
      _ ≤ (Fintype.card K : ℝ) * a * ∑ z, realTrace (W z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) hm0
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass
          (mul_nonneg (Nat.cast_nonneg _) ha)
  exact hmain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num))

/-- The sharp classical extraction endpoint, before substituting the concrete
protocol's proved good-map, leakage, and verification bounds. -/
theorem joint_extraction (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (ell : ℕ)
    (hcard : Fintype.card K = 2 ^ ell)
    (ρ : Z × Z → HermitianTC E) (good W : Z → HermitianTC E)
    (σ : HermitianTC E) (a d εbad : ℝ)
    (hW : ∀ z, Positive (W z)) (hσ : Positive σ) (hσtr : realTrace σ ≤ 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • σ - W z))
    (hmass : (∑ z, realTrace (W z)) ≤ 1)
    (hd : blockNorm (fun z => good z - W z) ≤ d)
    (hbad : blockNorm (fun zz => ρ zz - copyKey good zz) ≤ εbad) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      d + εbad + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a) := by
  have hpa := subnormalized_reference_hashing p hp h hh W σ a hW hσ hσtr ha hdom hmass
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hpa
  have happrox := approximation_cost p hp h good W d hd
  have hjoint := publicJoint_good_bound p hp h ρ good εbad hbad
  linarith

end CVQKD.V035Parallel.Classical

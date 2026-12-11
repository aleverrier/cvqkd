import CVQKD.Integration.ExtractionBridge

/-! Auxiliary subnormalised references, including the zero reference. The
single normalisation below occurs only after the final reference is assembled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z C K F E : Type*} [Fintype Z] [Fintype C] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [Fintype Z] [Fintype C] in
/-- A zero-mass positive reference forces every dominated positive block to vanish. -/
theorem dominated_zero_reference (ω : Z → HermitianTC E) (S : HermitianTC E) (a : ℝ)
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hs : realTrace S = 0)
    (hdom : ∀ z, Positive (a • S - ω z)) : S = 0 ∧ ∀ z, ω z = 0 := by
  have hzero : S = 0 := norm_eq_zero.mp (hS.traceNorm_eq.trans hs)
  refine ⟨hzero, fun z => ?_⟩
  have ht := (hdom z).trace_nonneg
  simp only [map_sub, map_smul, smul_eq_mul, hs, mul_zero, zero_sub] at ht
  exact norm_eq_zero.mp ((hω z).traceNorm_eq.trans (le_antisymm (by linarith) (hω z).trace_nonneg))

omit [Fintype C] in
/-- Tight reference-mass dependence, derived by a single final-reference
normalisation for positive mass and explicit vanishing at zero mass. -/
theorem subnormal_reference_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC E) (S : HermitianTC E) (a : ℝ)
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hs : realTrace S ≤ 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • S - ω z)) :
    secrecyDefect p h ω ≤ (1 / 2 : ℝ) *
      Real.sqrt ((Fintype.card K : ℝ) * a * realTrace S * ∑ z, realTrace (ω z)) ∧
    secrecyDefect p h ω ≤ (1 / 2 : ℝ) *
      Real.sqrt ((Fintype.card K : ℝ) * a * ∑ z, realTrace (ω z)) := by
  have tight : secrecyDefect p h ω ≤ (1 / 2 : ℝ) *
      Real.sqrt ((Fintype.card K : ℝ) * a * realTrace S * ∑ z, realTrace (ω z)) := by
    by_cases hz : realTrace S = 0
    · have hw := (dominated_zero_reference ω S a hω hS hz hdom).2
      have he : ω = 0 := funext hw
      simp [he, secrecyDefect, keyDefect, centered, pushforward, uniformKey, blockNorm]
    · have ht : 0 < realTrace S := lt_of_le_of_ne hS.trace_nonneg (Ne.symm hz)
      let σ := (realTrace S)⁻¹ • S
      have hσ : Positive σ := hS.smul (inv_nonneg.mpr ht.le)
      have hσt : realTrace σ = 1 := by simp [σ, ht.ne']
      have he : (a * realTrace S) • σ = a • S := by
        simp [σ, smul_smul, ht.ne']
      have hd (z : Z) : Positive ((a * realTrace S) • σ - ω z) := by rw [he]; exact hdom z
      have hb := leftover_hashing p hp h hh ω σ (a * realTrace S)
        hω hσ hσt (mul_nonneg ha ht.le) hd
      simpa only [mul_assoc] using hb
  refine ⟨tight, tight.trans ?_⟩
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have hmass := mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg (Fintype.card K)) ha)
  simpa only [mul_one] using mul_le_mul_of_nonneg_right hmass
    (Finset.sum_nonneg (fun z _ => (hω z).trace_nonneg))

omit [Fintype C] in
/-- Literal public seed and actual retained marginal, with key cardinality 2^ell. -/
theorem public_seed_subnormal_reference_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell)
    (ω : Z → HermitianTC E) (S : HermitianTC E) (a : ℝ)
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hs : realTrace S ≤ 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • S - ω z)) :
    (1 / 2 : ℝ) * ‖publicSeedState p h ω - publicSeedIdeal (K := K) p ω‖ ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a * realTrace S * ∑ z, realTrace (ω z)) ∧
    (1 / 2 : ℝ) * ‖publicSeedState p h ω - publicSeedIdeal (K := K) p ω‖ ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a * ∑ z, realTrace (ω z)) := by
  rw [← secrecyDefect_eq_publicSeed p hp h ω]
  simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using
    subnormal_reference_hashing p hp h hh ω S a hω hS hs ha hdom

/-- The full finite transcript is retained. Only the final assembled auxiliary
reference can be normalised inside the hashing lemma. -/
theorem subnormal_retained_extraction (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell)
    (good W : Z × C → HermitianTC E) (σ : C → HermitianTC E) (a d : ℝ)
    (hW : ∀ i, Positive (W i)) (hσ : ∀ c, Positive (σ c))
    (hσtr : (∑ c, realTrace (σ c)) ≤ 1) (ha : 0 ≤ a)
    (hdom : ∀ z c, operator (W (z,c)) ≤ a • operator (σ c))
    (hWmass : (∑ i, realTrace (W i)) ≤ 1)
    (hd : (∑ i, ‖good i - W i‖) ≤ d) :
    secrecyDefect p h (fun z => diagonalAssembly (fun c => good (z,c))) ≤
      d + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a) := by
  let assemble (f : Z × C → HermitianTC E) (z : Z) := diagonalAssembly (fun c => f (z,c))
  have hadom (z : Z) : Positive (a • diagonalAssembly σ - assemble W z) := by
    have he : diagonalAssembly (fun c => a • σ c - W (z,c)) =
        a • diagonalAssembly σ - assemble W z := by
      have hm := (diagonalAssemblyCLM (J := C) (E := E)).map_sub (a • σ) (fun c => W (z,c))
      rw [map_smul] at hm
      simpa only [diagonalAssemblyCLM_apply, Pi.sub_def, Pi.smul_def, assemble] using hm
    rw [← he]
    apply diagonalAssembly_positive
    intro c
    apply (operator_le_iff_positive_sub (W (z,c)) (a • σ c)).mp
    simpa only [map_smul] using hdom z c
  have hl := (subnormal_reference_hashing p hp h hh (assemble W) (diagonalAssembly σ) a
    (fun z => diagonalAssembly_positive _ (fun c => hW (z,c)))
    (diagonalAssembly_positive _ hσ) (by simpa only [diagonalAssembly_trace] using hσtr)
    ha hadom).2
  have hm : (∑ z, realTrace (assemble W z)) ≤ 1 := by
    simpa only [assemble, diagonalAssembly_trace, Fintype.sum_prod_type] using hWmass
  have he := approximation_cost p hp h (assemble good) (assemble W) d
    (by simpa only [assemble, blockNorm, ← diagonalAssembly_sub, diagonalAssembly_norm,
      Fintype.sum_prod_type] using hd)
  have hb : (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * a * ∑ z, realTrace (assemble W z)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (mul_nonneg (by positivity) ha)
  exact he.trans (by linarith)

end CVQKD.SecondSimplification

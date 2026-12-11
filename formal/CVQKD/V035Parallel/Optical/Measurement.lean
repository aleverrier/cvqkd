import CVQKD.VirtualSymmetry.CanonicalComparisonBase
import CVQKD.TraceClass.PositiveSeries

/-! The accepted full-record heterodyne amplitude as a concrete L2 contraction.
This turns a physical coherent frame expansion into an expansion of amplitudes,
without exchanging pointwise evaluation with an L2 integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical ENNReal
open MeasureTheory TopologicalSpace Filter
namespace CVQKD.V035Parallel.Optical
open CVQKD.Resolution CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

def measuredAmplitude (n : ℕ) (A : Set (Records n)) (ψ : PhysicalSpace n)
    (z : Records n) : CanonicalCopy n :=
  A.indicator (fun z => ((Real.pi ^ n)⁻¹ : ℂ) •
    eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (physicalEveEquiv n ψ)) z

theorem measuredAmplitude_rankOne (n : ℕ) (A : Set (Records n)) (ψ : PhysicalSpace n)
    (z : Records n) :
    rankOneHermitian (measuredAmplitude n A ψ z) =
      acceptedDensity n A (physicalToEve n (rankOneHermitian ψ)) z := by
  have hp : physicalToEve n (rankOneHermitian ψ) =
      rankOneHermitian (physicalEveEquiv n ψ) :=
    sandwichMap_rankOneHermitian (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap ψ
  rw [hp]
  by_cases hz : z ∈ A
  · simp only [measuredAmplitude, acceptedDensity, Set.indicator_of_mem hz,
      rawDensity, sandwichMap_rankOneHermitian,
      rankOneHermitian_smul_complex, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    congr 1
    rw [inv_pow, ← pow_mul, mul_comm n 2]
  · simp only [measuredAmplitude, acceptedDensity, Set.indicator_of_notMem hz]
    apply operator_injective
    ext v
    simp [rankOneHermitian_operator]

theorem measuredAmplitude_memLp (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : PhysicalSpace n) : MemLp (measuredAmplitude n A ψ) 2 (recordMeasure n) := by
  have hc : Continuous (fun z : Records n =>
      eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (physicalEveEquiv n ψ)) :=
    (continuous_opticalBra_apply (physicalEveEquiv n ψ)).comp (continuous_recordAmplitude n)
  have hm : AEStronglyMeasurable (measuredAmplitude n A ψ) (recordMeasure n) :=
    (hc.const_smul ((Real.pi ^ n)⁻¹ : ℂ)).aestronglyMeasurable.indicator hA
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := (traceCLM (H := CanonicalCopy n)).integrable_comp
    (integrable_acceptedDensity n hA (physicalToEve n (rankOneHermitian ψ)))
  change Integrable (fun z => realTrace (acceptedDensity n A
    (physicalToEve n (rankOneHermitian ψ)) z)) (recordMeasure n) at hi
  simpa only [← measuredAmplitude_rankOne, rankOneHermitian_trace] using hi

def measuredL2 (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : PhysicalSpace n) : Lp (CanonicalCopy n) 2 (recordMeasure n) :=
  (measuredAmplitude_memLp n hA ψ).toLp (measuredAmplitude n A ψ)

theorem measuredL2_ae (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : PhysicalSpace n) : measuredL2 n hA ψ =ᵐ[recordMeasure n] measuredAmplitude n A ψ :=
  (measuredAmplitude_memLp n hA ψ).coeFn_toLp

theorem measuredL2_norm_sq (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : PhysicalSpace n) :
    ‖measuredL2 n hA ψ‖ ^ 2 =
      ∫ z, realTrace (acceptedDensity n A (physicalToEve n (rankOneHermitian ψ)) z)
        ∂recordMeasure n := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [measuredL2_ae n hA ψ] with z hz
  rw [hz, ← measuredAmplitude_rankOne, rankOneHermitian_trace,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem measuredL2_norm_le (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : PhysicalSpace n) : ‖measuredL2 n hA ψ‖ ≤ ‖ψ‖ := by
  have h := integral_acceptedDensity_trace_le n hA
    (physicalToEve_positive n (rankOneHermitian_positive ψ))
  change (∫ z, realTrace (acceptedDensity n A (physicalToEve n (rankOneHermitian ψ)) z)
    ∂recordMeasure n) ≤ realTrace (physicalToEve n (rankOneHermitian ψ)) at h
  rw [← measuredL2_norm_sq n hA ψ, physicalToEve_trace, rankOneHermitian_trace] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def measuredL2Map (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A) :
    PhysicalSpace n →L[ℂ] Lp (CanonicalCopy n) 2 (recordMeasure n) :=
  LinearMap.mkContinuous
    { toFun := measuredL2 n hA
      map_add' := by
        intro ψ φ
        apply Lp.ext
        filter_upwards [measuredL2_ae n hA (ψ + φ), measuredL2_ae n hA ψ,
          measuredL2_ae n hA φ, Lp.coeFn_add (measuredL2 n hA ψ) (measuredL2 n hA φ)]
          with z hsum hψ hφ hadd
        rw [hsum, hadd, Pi.add_apply, hψ, hφ]
        by_cases hz : z ∈ A <;> simp [measuredAmplitude, hz, map_add, smul_add]
      map_smul' := by
        intro c ψ
        apply Lp.ext
        filter_upwards [measuredL2_ae n hA (c • ψ), measuredL2_ae n hA ψ,
          Lp.coeFn_smul c (measuredL2 n hA ψ)] with z hsm hψ hsmul
        change (measuredL2 n hA (c • ψ)) z = (c • measuredL2 n hA ψ) z
        rw [hsm, hsmul, Pi.smul_apply, hψ]
        by_cases hz : z ∈ A
        · simp only [measuredAmplitude, Set.indicator_of_mem hz, map_smul]
          exact smul_comm _ _ _
        · simp only [measuredAmplitude, Set.indicator_of_notMem hz, smul_zero] }
    1 (fun ψ => by
      change ‖measuredL2 n hA ψ‖ ≤ 1 * ‖ψ‖
      simpa only [one_mul] using measuredL2_norm_le n hA ψ)

/-- A physical Bochner expansion is sent to the actual joint amplitude
expansion by the constructed bounded linear measurement map. -/
theorem measuredL2Map_expansion {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (a : P → ℂ) (φ : P → PhysicalSpace n) (ψ : PhysicalSpace n)
    (hi : Integrable (fun p => a p • φ p) ν)
    (he : (∫ p, a p • φ p ∂ν) = ψ) :
    (∫ p, a p • measuredL2Map n hA (φ p) ∂ν) = measuredL2Map n hA ψ := by
  have h := (measuredL2Map n hA).integral_comp_comm hi
  simpa only [map_smul, he] using h

end CVQKD.V035Parallel.Optical

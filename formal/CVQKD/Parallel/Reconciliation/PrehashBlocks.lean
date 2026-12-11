import CVQKD.Parallel.Reconciliation.PrehashKernel
import CVQKD.TraceClass.TraceNormBlocks

/-! Exact bridges from finite families to the already existing classical
block-diagonal trace-class operators. No new cq-state representation is built. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {I E : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A finite-family difference has exactly the actual cq trace norm. -/
theorem finiteFamily_distance_eq (w v : I → HermitianTC E) :
    ‖diagonalAssembly w - diagonalAssembly v‖ = ∑ i, ‖w i - v i‖ := by
  rw [← diagonalAssembly_sub, diagonalAssembly_norm]

/-- Componentwise domination is exactly the order of the assembled cq
operators, including constant raw-key reference blocks representing I_Z. -/
theorem finiteFamily_operator_le_iff (w v : I → HermitianTC E) :
    operator (diagonalAssembly w) ≤ operator (diagonalAssembly v) ↔
      ∀ i, operator (w i) ≤ operator (v i) := by
  rw [operator_le_iff_positive_sub, ← diagonalAssembly_sub, diagonalAssembly_positive_iff]
  simp_rw [operator_le_iff_positive_sub]

/-- The finite classical transition contracts the genuine cq trace norm into
the original integrated continuous trace-norm difference, with constant one. -/
theorem FiniteClassicalKernel.mapDensity_assembled_distance_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SeparableSpace E]
    (K : FiniteClassicalKernel X I) {w v : X → HermitianTC E}
    (hw : Integrable w μ) (hv : Integrable v μ)
    (hwp : ∀ᵐ x ∂μ, Positive (w x)) (hvp : ∀ᵐ x ∂μ, Positive (v x)) :
    ‖diagonalAssembly (K.mapDensity w μ) - diagonalAssembly (K.mapDensity v μ)‖ ≤
      ∫ x, ‖w x - v x‖ ∂μ := by
  rw [finiteFamily_distance_eq]
  exact K.mapDensity_distance_le hw hv hwp hvp

end CVQKD.Parallel.Reconciliation

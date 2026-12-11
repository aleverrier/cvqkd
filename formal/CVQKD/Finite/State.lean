import CVQKD.Finite.PartialTrace
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-! State and block conventions from the reviewed finite-dimensional target. -/
open scoped ComplexOrder
namespace CVQKD

variable {ι : Type*} [Fintype ι]

/-- Positive with total mass at most one; no renormalisation. -/
def Subnormalised (ω : Matrix ι ι ℂ) : Prop :=
  ω.PosSemidef ∧ (Matrix.trace ω).re ≤ 1

/-- The fixed classical label determines which matrix entries must vanish. -/
def BlockDiagonalOn {Y : Type*} (label : ι → Y) (M : Matrix ι ι ℂ) : Prop :=
  ∀ i j, label i ≠ label j → M i j = 0

/-- Physlib's partial trace is definitionally the original project convention. -/
theorem partialTraceX_eq_traceLeft {X Q : Type*} [Fintype X]
    (ω : Matrix (X × Q) (X × Q) ℂ) : partialTraceX ω = ω.traceLeft := rfl

end CVQKD

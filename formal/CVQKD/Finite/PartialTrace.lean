import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic

/-!
Finite partial trace in a fixed product basis. This file contains no domination
transfer claim. Its trace identity is a foundational bookkeeping result only.
-/

namespace CVQKD

variable {X Q : Type*} [Fintype X] [Fintype Q]

/-- Trace out the first register X, retaining Q. -/
def partialTraceX (ω : Matrix (X × Q) (X × Q) ℂ) : Matrix Q Q ℂ :=
  fun q r => ∑ x, ω (x, q) (x, r)

/-- Partial trace preserves the total complex trace, also for nonpositive inputs. -/
theorem trace_partialTraceX (ω : Matrix (X × Q) (X × Q) ℂ) :
    Matrix.trace (partialTraceX ω) = Matrix.trace ω := by
  simp only [partialTraceX, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  exact Finset.sum_comm

end CVQKD

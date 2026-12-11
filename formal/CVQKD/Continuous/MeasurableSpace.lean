import QuantumInfo.ForMathlib.HermitianMat.CFC
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Explicit Borel structures for the finite matrix spaces used by continuous records. -/
noncomputable section
namespace CVQKD.Continuous
variable {n : Type*} [Fintype n] [DecidableEq n]
scoped instance matrixMeasurableSpace : MeasurableSpace (Matrix n n ℂ) := borel _
scoped instance matrixBorelSpace : BorelSpace (Matrix n n ℂ) := ⟨rfl⟩
scoped instance hermitianMeasurableSpace : MeasurableSpace (HermitianMat n ℂ) := borel _
scoped instance hermitianBorelSpace : BorelSpace (HermitianMat n ℂ) := ⟨rfl⟩
end CVQKD.Continuous

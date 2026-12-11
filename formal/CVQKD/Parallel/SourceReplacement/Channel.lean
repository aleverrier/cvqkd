import CVQKD.Parallel.SourceReplacement.Output

/-! Connection of the isometric endpoint to the checked full trace-class
sandwich channel API. This file does not assert a general dilation theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The arbitrary whole-block isometry as a checked complex-linear trace-class map. -/
def blockChannel (n : ℕ) (A : BlockAttack n E) :
    TC (Space (Fin n)) →ₗ[ℂ] TC (EveSpace (Occupation (Fin n)) E) :=
  crossMap A.toContinuousLinearMap A.toContinuousLinearMap

/-- Trace preservation for every trace-class input, without an energy restriction. -/
theorem blockChannel_trace (n : ℕ) (A : BlockAttack n E) (T : TC (Space (Fin n))) :
    trace (blockChannel n A T) = trace T := trace_isometry A T

theorem blockChannel_positive (n : ℕ) (A : BlockAttack n E)
    (T : TC (Space (Fin n))) (hT : T.val.IsPositive) :
    (blockChannel n A T).val.IsPositive := CVQKD.TraceClass.sandwich_positive _ hT

/-- The Hermitian realization is the project's existing continuous sandwich map. -/
theorem blockChannel_hermitian (n : ℕ) (A : BlockAttack n E)
    (T : HermitianTC (Space (Fin n))) :
    blockChannel n A (toTC T) = toTC (sandwichCLM A.toContinuousLinearMap T) := rfl

/-- Actual finite ancillary extension, with arbitrary Hilbert Bob/Eve output. -/
def blockChannelAmplification (n : ℕ) (A : BlockAttack n E)
    (I : Type*) [Fintype I] : TC (Blocks I (Space (Fin n))) →ₗ[ℂ]
      TC (Blocks I (EveSpace (Occupation (Fin n)) E)) :=
  crossMap (onOutput A.toContinuousLinearMap) (onOutput A.toContinuousLinearMap)

theorem blockChannelAmplification_block (n : ℕ) (A : BlockAttack n E)
    (I : Type*) [Fintype I] (T : TC (Blocks I (Space (Fin n)))) (i j : I) :
    block (blockChannelAmplification n A I T) i j = blockChannel n A (block T i j) :=
  block_outputCross _ _ _ _ _

/-- Complete positivity at every finite ancillary size, with the actual block
identification proved above. -/
theorem blockChannel_completelyPositive (n : ℕ) (A : BlockAttack n E)
    (I : Type*) [Fintype I] (T : TC (Blocks I (Space (Fin n)))) (hT : T.val.IsPositive) :
    (blockChannelAmplification n A I T).val.IsPositive :=
  CVQKD.TraceClass.sandwich_positive _ hT

/-- The block attack on the original AB optical input: identity on Alice,
then regroup the entire output into AB tensor Eve. -/
def opticalBlockMap (n : ℕ) (A : BlockAttack n E) :
    Space (ABModes n) →L[ℂ] EveSpace (Occupation (ABModes n)) E :=
  (abEveSplit n).symm.toLinearIsometry.toContinuousLinearMap ∘L
    onTransmitted n A.toContinuousLinearMap ∘L (abSplit n).toLinearIsometry.toContinuousLinearMap

def opticalBlockIsometry (n : ℕ) (A : BlockAttack n E) :
    Space (ABModes n) →ₗᵢ[ℂ] EveSpace (Occupation (ABModes n)) E where
  toLinearMap := (opticalBlockMap n A).toLinearMap
  norm_map' ψ := by
    change ‖(abEveSplit n).symm (onTransmitted n A.toContinuousLinearMap (abSplit n ψ))‖ = ‖ψ‖
    rw [(abEveSplit n).symm.norm_map, onTransmitted_norm, (abSplit n).norm_map]

theorem opticalBlockMap_source (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    opticalBlockMap n A (opticalSource n p) = attackedSource n p A := by
  change (abEveSplit n).symm
    (onTransmitted n A.toContinuousLinearMap (abSplit n (opticalSource n p))) = _
  rw [abSplit_opticalSource]
  rfl

/-- The state used by sourceReplacement_density is exactly the actual block
sandwich channel applied to the original squeezed optical pure state. -/
theorem attackedState_eq_channel (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    attackedState n p A = sandwichMap (opticalBlockMap n A)
      (rankOneHermitian (opticalSource n p)) := by
  rw [sandwichMap_rankOneHermitian, opticalBlockMap_source]
  rfl

end CVQKD.Parallel.SourceReplacement

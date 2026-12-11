import CVQKD.Channels.Normal
import CVQKD.TraceClass.OutputAction
import CVQKD.TraceClass.MatrixInterface

/-! A bounded projection followed by a finite-input CP map is CP on every
finite ancillary trace-class extension. This is proved for the actual entrywise
amplification, with unrestricted Hilbert input and output. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.Channels ContinuousLinearMap
variable {I L H G : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem matrixEquiv_symm_entry (T : TC (EuclideanSpace ℂ I)) (a b : I) :
    matrixEquiv.symm T a b = inner ℂ (EuclideanSpace.basisFun I ℂ a)
      (T.val (EuclideanSpace.basisFun I ℂ b)) := by
  change Matrix.toEuclideanLin.symm T.val.toLinearMap a b = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_symm,
    LinearMap.toMatrix_apply]
  exact (EuclideanSpace.basisFun I ℂ).repr_apply_apply _ _

/-- The finite collection of precomposed coordinate kets. -/
def ancillaryCoordinateKets (C : H →L[ℂ] EuclideanSpace ℂ I) (L : Type*) [Fintype L] :
    EuclideanSpace ℂ (L × I) →L[ℂ] Blocks L H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ q : L × I, v q • insert q.1 (C.adjoint (EuclideanSpace.basisFun I ℂ q.2))
      map_add' := by intro v w; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c v; simp [smul_smul, Finset.smul_sum] }

theorem ancillaryCoordinateKets_basis (C : H →L[ℂ] EuclideanSpace ℂ I) (q : L × I) :
    ancillaryCoordinateKets C L (EuclideanSpace.basisFun (L × I) ℂ q) =
      insert q.1 (C.adjoint (EuclideanSpace.basisFun I ℂ q.2)) := by
  simp [ancillaryCoordinateKets, EuclideanSpace.basisFun_apply]

/-- Exact coordinate identity, including every off-diagonal ancillary block. -/
theorem precomposed_matrix_entry (C : H →L[ℂ] EuclideanSpace ℂ I)
    (T : TC (Blocks L H)) (l m : L) (a b : I) :
    matrixEquiv.symm (crossMap (ancillaryCoordinateKets C L).adjoint
      (ancillaryCoordinateKets C L).adjoint T) (l,a) (m,b) =
        matrixEquiv.symm (crossMap C C (block T l m)) a b := by
  rw [matrixEquiv_symm_entry, matrixEquiv_symm_entry]
  simp only [crossMap_val, comp_apply, adjoint_adjoint, adjoint_inner_right,
    ancillaryCoordinateKets_basis, insert_inner]
  rw [← adjoint_inner_left C]
  rfl

/-- The projected-then-finite-channel map, on the original complex trace class. -/
def projectedCPMap (C : H →L[ℂ] EuclideanSpace ℂ I)
    (R : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC G) : TC H →ₗ[ℂ] TC G :=
  R.comp (crossMap C C)

/-- Matrix-input complete positivity implies positivity of every actual
finite ancillary amplification after bounded precomposition. -/
theorem projectedCPMap_completely_positive (C : H →L[ℂ] EuclideanSpace ℂ I)
    (R : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC G)
    (hR : CompletelyPositive (R.comp matrixEquiv.toLinearMap))
    (L : Type) [Fintype L] (T : TC (Blocks L H)) (hT : T.val.IsPositive) :
    (finiteAmplification (projectedCPMap C R) L T).val.IsPositive := by
  let B := ancillaryCoordinateKets C L
  let X := matrixEquiv.symm (crossMap B.adjoint B.adjoint T)
  have hX : X.PosSemidef := by
    rw [← matrixEquiv_positive, LinearEquiv.apply_symm_apply]
    exact hT.conj_adjoint B.adjoint
  have hp := hR L X hX
  have he : finiteAmplification (projectedCPMap C R) L T =
      amplification (R.comp matrixEquiv.toLinearMap) X := by
    apply block_ext
    intro l m
    rw [finiteAmplification_block, block_amplification]
    change R (crossMap C C (block T l m)) = R (matrixEquiv (fun a b => X (l,a) (m,b)))
    congr 1
    apply matrixEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    ext a b
    exact (precomposed_matrix_entry C T l m a b).symm
  rwa [he]

end CVQKD.SecondSimplification

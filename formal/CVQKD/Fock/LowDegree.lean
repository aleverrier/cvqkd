import CVQKD.Fock.FiniteCoherent
import Mathlib.Tactic

/-! Independent low-degree checks using the actual factorial-weighted
occupation embedding and finite creation/differentiation adjoint relation.
No determinant kernel or sector-overlap formula is used. -/

noncomputable section
open scoped BigOperators ComplexConjugate
open MvPolynomial
namespace CVQKD.Fock

/-- Finite-polynomial annihilation paired with one invariant pair creator. -/
def pairAnnihilation (n : ℕ) (i j : Fin 2) :
    MvPolynomial (PhysicalModes n) ℂ →ₗ[ℂ] MvPolynomial (PhysicalModes n) ℂ :=
  ∑ r : Fin n,
    (pderiv (Sum.inr (r, j))).toLinearMap.comp (pderiv (Sum.inl (r, i))).toLinearMap

@[simp] theorem pairAnnihilation_apply (n : ℕ) (i j : Fin 2)
    (q : MvPolynomial (PhysicalModes n) ℂ) :
    pairAnnihilation n i j q =
      ∑ r : Fin n, pderiv (Sum.inr (r, j)) (pderiv (Sum.inl (r, i)) q) := by
  simp [pairAnnihilation]

theorem pairPolynomial_adjoint (n : ℕ) (i j : Fin 2)
    (p q : MvPolynomial (PhysicalModes n) ℂ) :
    inner ℂ (polynomialVector (pairPolynomial n i j * p)) (polynomialVector q) =
      inner ℂ (polynomialVector p) (polynomialVector (pairAnnihilation n i j q)) := by
  rw [pairPolynomial, Finset.sum_mul, map_sum, sum_inner, pairAnnihilation_apply,
    map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc, polynomialVector_X_adjoint, polynomialVector_X_adjoint]

theorem pderiv_pair_left (n : ℕ) (r : Fin n) (i a b : Fin 2) :
    pderiv (Sum.inl (r, i)) (pairPolynomial n a b) =
      if i = a then X (Sum.inr (r, b)) else 0 := by
  classical
  by_cases h : i = a
  · subst a
    simp [pairPolynomial, pderiv_X, Pi.single_apply]
  · simp [pairPolynomial, pderiv_X, h, Ne.symm h]

theorem pderiv_pair_right (n : ℕ) (r : Fin n) (j a b : Fin 2) :
    pderiv (Sum.inr (r, j)) (pairPolynomial n a b) =
      if j = b then X (Sum.inl (r, a)) else 0 := by
  classical
  by_cases h : j = b
  · subst b
    simp [pairPolynomial, pderiv_X, Pi.single_apply]
  · simp [pairPolynomial, pderiv_X, h, Ne.symm h]

theorem pairAnnihilation_pair (n : ℕ) (i j a b : Fin 2) :
    pairAnnihilation n i j (pairPolynomial n a b) =
      if i = a ∧ j = b then C (n : ℂ) else 0 := by
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [pairAnnihilation_apply, pderiv_pair_left, pderiv_X,
      hi, hj, Ne.symm, nsmul_eq_mul]

/-- Actual occupation vacuum, normalized without a postulated Gram matrix. -/
theorem lowDegree_vacuum_inner (n : ℕ) :
    inner ℂ (polynomialVector (1 : MvPolynomial (PhysicalModes n) ℂ))
      (polynomialVector 1) = 1 := by
  simp only [polynomialVector_one, occupationKet_inner, ite_true]

/-- Degree-one pair Gram matrix in the actual occupation inner product. -/
theorem pairPolynomial_inner (n : ℕ) (i j a b : Fin 2) :
    inner ℂ (polynomialVector (pairPolynomial n i j))
      (polynomialVector (pairPolynomial n a b)) =
      if i = a ∧ j = b then (n : ℂ) else 0 := by
  conv_lhs => arg 2; rw [← mul_one (pairPolynomial n i j)]
  rw [pairPolynomial_adjoint, pairAnnihilation_pair]
  split_ifs <;> simp only [polynomialVector_one, occupationKet_inner_vector,
    polynomialVector_apply, occupationWeight_zero, Complex.ofReal_one, one_mul,
    coeff_C, map_zero, lp.coeFn_zero, Pi.zero_apply, ite_true]

/-- A crossed degree-two annihilation leaves exactly one pair polynomial. -/
theorem pairAnnihilation_cross (n : ℕ) :
    pairAnnihilation n 0 0 (pairPolynomial n 0 1 * pairPolynomial n 1 0) =
      pairPolynomial n 1 1 := by
  rw [pairAnnihilation_apply]
  change (∑ r : Fin n, _) = ∑ r : Fin n, _
  apply Finset.sum_congr rfl
  intro r _
  simp [pderiv_pair_left, pderiv_pair_right, pderiv_X, mul_comm]

/-- Disjoint species give n copies of the untouched pair. -/
theorem pairAnnihilation_disjoint (n : ℕ) (i j a b : Fin 2)
    (hi : i ≠ a) (hj : j ≠ b) :
    pairAnnihilation n i j (pairPolynomial n i j * pairPolynomial n a b) =
      (n : ℂ) • pairPolynomial n a b := by
  rw [pairAnnihilation_apply]
  have h (r : Fin n) :
      pderiv (Sum.inr (r, j))
        (pderiv (Sum.inl (r, i)) (pairPolynomial n i j * pairPolynomial n a b)) =
      pairPolynomial n a b := by
    simp [pderiv_pair_left, pderiv_pair_right, pderiv_X, hi, hj]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul, smul_eq_C_mul]

/-- The repeated species calculation retains the two collision terms. -/
theorem pairAnnihilation_square (n : ℕ) (i j : Fin 2) :
    pairAnnihilation n i j (pairPolynomial n i j ^ 2) =
      (2 * ((n : ℂ) + 1)) • pairPolynomial n i j := by
  rw [pairAnnihilation_apply]
  have h (r : Fin n) :
      pderiv (Sum.inr (r, j)) (pderiv (Sum.inl (r, i)) (pairPolynomial n i j ^ 2)) =
      2 * pairPolynomial n i j +
        2 * (X (Sum.inl (r, i)) * X (Sum.inr (r, j))) := by
    simp [pow_two, pderiv_pair_left, pderiv_pair_right, pderiv_X]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]
  change n • (2 * pairPolynomial n i j) + 2 * pairPolynomial n i j = _
  simp [nsmul_eq_mul, smul_eq_C_mul]
  norm_num [map_ofNat]
  ring

/-- Exact degree-one norm, including the zero-copy boundary. -/
theorem pairPolynomial_norm_sq (n : ℕ) (i j : Fin 2) :
    ‖polynomialVector (pairPolynomial n i j)‖ ^ 2 = (n : ℝ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), pairPolynomial_inner]
  simp

/-- Two distinct left and right species retain the product n² norm. -/
theorem disjointPair_inner_self (n : ℕ) (i j a b : Fin 2)
    (hi : i ≠ a) (hj : j ≠ b) :
    inner ℂ (polynomialVector (pairPolynomial n i j * pairPolynomial n a b))
      (polynomialVector (pairPolynomial n i j * pairPolynomial n a b)) = (n : ℂ) ^ 2 := by
  rw [pairPolynomial_adjoint, pairAnnihilation_disjoint n i j a b hi hj]
  simp only [map_smul, inner_smul_right, pairPolynomial_inner, and_self, ite_true]
  ring

theorem disjointPair_norm_sq (n : ℕ) (i j a b : Fin 2)
    (hi : i ≠ a) (hj : j ≠ b) :
    ‖polynomialVector (pairPolynomial n i j * pairPolynomial n a b)‖ ^ 2 = (n : ℝ) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), disjointPair_inner_self n i j a b hi hj]
  simp [pow_two]

/-- The degree-two crossing is nonzero; the pair monomials are not orthogonal. -/
theorem crossedPair_inner (n : ℕ) :
    inner ℂ (polynomialVector (pairPolynomial n 0 0 * pairPolynomial n 1 1))
      (polynomialVector (pairPolynomial n 0 1 * pairPolynomial n 1 0)) = (n : ℂ) := by
  rw [pairPolynomial_adjoint, pairAnnihilation_cross, pairPolynomial_inner]
  simp

theorem diagonalPair_norm_sq (n : ℕ) :
    ‖polynomialVector (pairPolynomial n 0 0 * pairPolynomial n 1 1)‖ ^ 2 = (n : ℝ) ^ 2 :=
  disjointPair_norm_sq n 0 0 1 1 (by decide) (by decide)

theorem crossedPair_norm_sq (n : ℕ) :
    ‖polynomialVector (pairPolynomial n 0 1 * pairPolynomial n 1 0)‖ ^ 2 = (n : ℝ) ^ 2 :=
  disjointPair_norm_sq n 0 1 1 0 (by decide) (by decide)

/-- Repeated pair occupations have the factorial-weighted collision norm. -/
theorem squaredPair_inner_self (n : ℕ) (i j : Fin 2) :
    inner ℂ (polynomialVector (pairPolynomial n i j ^ 2))
      (polynomialVector (pairPolynomial n i j ^ 2)) = 2 * (n : ℂ) * (n + 1) := by
  conv_lhs => arg 2; rw [pow_two]
  rw [pairPolynomial_adjoint, pairAnnihilation_square]
  simp only [map_smul, inner_smul_right, pairPolynomial_inner, and_self, ite_true]
  ring

theorem squaredPair_norm_sq (n : ℕ) (i j : Fin 2) :
    ‖polynomialVector (pairPolynomial n i j ^ 2)‖ ^ 2 = 2 * (n : ℝ) * (n + 1) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), squaredPair_inner_self]
  simp

end CVQKD.Fock

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators ComplexConjugate

namespace CVQKD.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bilinear Wick contraction. Allowing a polynomial coefficient ring makes
this the contraction of one side of a bipartite creation polynomial. -/
theorem linear_form_bilinear_contraction {R : Type*} [CommSemiring R]
    (a b : ι → R) (k : ℕ) :
    (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset ι) k,
      (∏ i, (m i).factorial : R) *
        ((Nat.multinomial Finset.univ m : R) * ∏ i, a i ^ m i) *
        ((Nat.multinomial Finset.univ m : R) * ∏ i, b i ^ m i)) =
      (k.factorial : R) * (∑ i, a i * b i) ^ k := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hsum : (∑ i, m i) = k := by
    simpa using (Finset.mem_piAntidiag.mp hm).1
  have hfact : (∏ i, (m i).factorial : R) * (Nat.multinomial Finset.univ m : R) =
      (k.factorial : R) := by
    simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (fun j : ℕ => (j : R))
      ((Nat.multinomial_spec Finset.univ m).trans (congrArg Nat.factorial hsum))
  simp only [mul_pow, Finset.prod_mul_distrib]
  calc
    _ = ((∏ i, ↑(m i).factorial) * ↑(Nat.multinomial Finset.univ m)) *
      (↑(Nat.multinomial Finset.univ m) * ((∏ i, a i ^ m i) * ∏ i, b i ^ m i)) := by ring
    _ = _ := by rw [hfact]

/-- The finite Wick contraction with occupation-factorial weights.
The coefficient factor is the actual multinomial coefficient of a power of a
linear form, before division by the coherent-sector `k!`. -/
theorem linear_form_factorial_contraction (a b : ι → ℂ) (k : ℕ) :
    (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset ι) k,
      (∏ i, (m i).factorial : ℂ) *
        conj ((Nat.multinomial Finset.univ m : ℂ) * ∏ i, a i ^ m i) *
        ((Nat.multinomial Finset.univ m : ℂ) * ∏ i, b i ^ m i)) =
      (k.factorial : ℂ) * (∑ i, conj (a i) * b i) ^ k := by
  simpa only [map_mul, map_natCast, map_prod, map_pow] using
    linear_form_bilinear_contraction (fun i => conj (a i)) b k

omit [DecidableEq ι] in
/-- The multinomial factor above is the actual coefficient of the linear-form
polynomial at the physical occupation function. -/
theorem coeff_linear_form_pow {R : Type*} [CommSemiring R] (a : ι → R) (m : ι → ℕ) (k : ℕ)
    (hm : ∑ i, m i = k) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m)
      ((∑ i, a i • MvPolynomial.X i : MvPolynomial ι R) ^ k) =
      (Nat.multinomial Finset.univ m : R) * ∏ i, a i ^ m i := by
  rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype]
  have hsum : (Finsupp.equivFunOnFinite.symm m).sum (fun _ j => j) = k := by
    simpa [Finsupp.sum_fintype] using hm
  rw [if_pos hsum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Bilinear contraction, using actual coefficients and a coefficient semiring
that may itself be a polynomial ring. -/
theorem linear_form_coeff_bilinear_contraction {R : Type*} [CommSemiring R]
    (a b : ι → R) (k : ℕ) :
    (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset ι) k,
      (∏ i, (m i).factorial : R) *
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m)
          ((∑ i, a i • MvPolynomial.X i : MvPolynomial ι R) ^ k) *
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m)
          ((∑ i, b i • MvPolynomial.X i : MvPolynomial ι R) ^ k)) =
      (k.factorial : R) * (∑ i, a i * b i) ^ k := by
  rw [← linear_form_bilinear_contraction a b k]
  apply Finset.sum_congr rfl
  intro m hm
  have hsum : ∑ i, m i = k := by simpa using (Finset.mem_piAntidiag.mp hm).1
  rw [coeff_linear_form_pow a m k hsum, coeff_linear_form_pow b m k hsum]

/-- Finite Wick contraction written literally with polynomial coefficients. -/
theorem linear_form_coeff_contraction (a b : ι → ℂ) (k : ℕ) :
    (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset ι) k,
      (∏ i, (m i).factorial : ℂ) *
        conj (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m)
          ((∑ i, a i • MvPolynomial.X i : MvPolynomial ι ℂ) ^ k)) *
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m)
          ((∑ i, b i • MvPolynomial.X i : MvPolynomial ι ℂ) ^ k)) =
      (k.factorial : ℂ) * (∑ i, conj (a i) * b i) ^ k := by
  rw [← linear_form_factorial_contraction a b k]
  apply Finset.sum_congr rfl
  intro m hm
  have hsum : ∑ i, m i = k := by simpa using (Finset.mem_piAntidiag.mp hm).1
  rw [coeff_linear_form_pow a m k hsum, coeff_linear_form_pow b m k hsum]

end CVQKD.Fock

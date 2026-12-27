/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.CyclicExpansion.Basic

/-! # Lower bound for coefficient mass of a nonunit
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open Finset

/-- A Laurent polynomial that is neither zero nor a unit has coefficients of absolute sum at
least two. -/
theorem two_le_sum_abs_coeff {P : ℤ[T;T⁻¹]} (h0 : P ≠ 0) (h1 : ¬ IsUnit P) :
    (2 : ℝ) ≤ ∑ l ∈ P.coeff.support, |(P.coeff l : ℝ)| := by
  classical
  have hone : ∀ l ∈ P.coeff.support, (1 : ℝ) ≤ |(P.coeff l : ℝ)| := fun l hl => by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 hl)
  by_cases h2 : 2 ≤ P.coeff.support.card
  · refine le_trans ?_ (card_nsmul_le_sum _ _ _ hone)
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast h2
  have hne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h =>
    h0 (AddMonoidAlgebra.ext h)
  obtain ⟨l, hl⟩ := card_eq_one.1 (by have := hne.card_pos; omega : P.coeff.support.card = 1)
  rw [hl, sum_singleton]
  have hP : P = AddMonoidAlgebra.single l (P.coeff l) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
    rw [Finsupp.sum, hl, sum_singleton]
  have hl' : P.coeff l ≠ 0 := Finsupp.mem_support_iff.1 (hl ▸ mem_singleton_self l)
  have hu : ¬ IsUnit (P.coeff l) := fun hu => h1 <| by
    rw [hP, LaurentPolynomial.single_eq_C_mul_T]
    exact (hu.map _).mul (LaurentPolynomial.isUnit_T l)
  rw [← Int.cast_abs]
  exact_mod_cast (show (2 : ℤ) ≤ |P.coeff l| by
    rw [Int.isUnit_iff_abs_eq] at hu
    have := Int.one_le_abs hl'
    omega)

end CatLib.CyclicExpansion

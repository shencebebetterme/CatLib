/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:19:44 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralGram
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Choose

/-! # Bounding the number of unit columns in an integral Gram factor

Pairwise orthogonal rows of a nonnegative matrix have disjoint supports.
Each one meeting row `r` uses at least one coordinate of its squared norm
that cannot come from a column equal to the basis vector at `r`.
-/

@[expose] public section
namespace CatLib.IntegralGram
open Matrix

/-- The column at `j` is the standard basis vector at `r`. -/
def IsUnitColumn {I J : Type*} [DecidableEq I] (F : Matrix I J ℤ) (r : I) (j : J) : Prop :=
  ∀ i, F i j = if i = r then 1 else 0

/-- A family of mutually orthogonal rows, all different from `r` and
pairing nontrivially with it, bounds the number of copies of its unit
column in any nonnegative integral factor of the Gram matrix. -/
theorem unitColumn_bound {I J S : Type*} [DecidableEq I] [Fintype J] [Fintype S]
    (F : Matrix I J ℤ) (G : Matrix I I ℤ) (r : I) (blocks : S → I)
    (pos : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = G)
    (hne : ∀ a, blocks a ≠ r) (meet : ∀ a, G r (blocks a) ≠ 0)
    (apart : ∀ a b, a ≠ b → G (blocks a) (blocks b) = 0) :
    Nat.card {j // IsUnitColumn F r j} + Fintype.card S ≤ (G r r).toNat := by
  classical
  have common (a : S) : ∃ j, F r j ≠ 0 ∧ F (blocks a) j ≠ 0 := by
    have ne := meet a
    rw [← gram, Matrix.mul_apply] at ne
    obtain ⟨j,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact ⟨j, left_ne_zero_of_mul nz, right_ne_zero_of_mul nz⟩
  choose pick row block using common
  have inj : Function.Injective pick := by
    intro a b eq
    by_contra ne
    have zero : ∑ j, F (blocks a) j * F (blocks b) j = 0 := by
      change (F * Fᵀ) (blocks a) (blocks b) = 0
      rw [gram, apart a b ne]
    have le := Finset.single_le_sum (f := fun j => F (blocks a) j * F (blocks b) j)
      (fun j _ => mul_nonneg (pos _ j) (pos _ j)) (Finset.mem_univ (pick a))
    exact mul_ne_zero (block a) (eq.symm ▸ block b)
      (le_antisymm (le.trans_eq zero) (mul_nonneg (pos _ _) (pos _ _)))
  let U := {j // IsUnitColumn F r j}
  let f : U ⊕ S → J := Sum.elim Subtype.val pick
  have distinct : Function.Injective f := by
    refine Subtype.val_injective.sumElim inj ?_
    intro j a eq
    apply block a
    rw [← eq, j.property, ite_eq_right (hne a)]
  have bound : (∑ _ : U ⊕ S, (1 : ℤ)) ≤ ∑ j, F r j * F r j := by
    refine Finset.sum_le_sum_of_injOn f distinct.injOn (Finset.subset_univ _) ?_
      (fun _ _ _ => mul_self_nonneg _)
    rintro (j|a) _
    · change 1 ≤ F r j.val * F r j.val
      rw [j.property, ite_eq_left rfl, one_mul]
    · have h := mul_self_pos.mpr (row a)
      change 1 ≤ F r (pick a) * F r (pick a)
      omega
  change _ ≤ (F * Fᵀ) r r at bound
  rw [gram, Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul, mul_one] at bound
  rw [Nat.card_eq_fintype_card]
  change Fintype.card U + Fintype.card S ≤ _
  omega

end CatLib.IntegralGram

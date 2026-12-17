/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:25:52 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting Hermitian unit vectors over the field of order four

Every nonzero scalar has norm one. Splitting off the first coordinate
gives simultaneous recurrences for vectors of norms zero and one.
-/

@[expose] public section
namespace CatLib.Unitary
open Finset

variable {F : Type*} [Field F] [StarRing F] {n : ℕ}

/-- Standard Hermitian product, conjugate-linear in the first variable. -/
def hermitianProduct (x y : Fin n → F) : F := ∑ i, star (x i) * y i

/-- Vectors of a given Hermitian norm. -/
abbrev normFiber (n : ℕ) (a : F) := {x : Fin n → F // hermitianProduct x x = a}

private theorem product_cons (t : F) (x : Fin n → F) :
    hermitianProduct (Fin.cons t x) (Fin.cons t x) = star t * t + hermitianProduct x x := by
  simp only [hermitianProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private def splitFiber (n : ℕ) (a : F) :
    normFiber (n+1) a ≃ Σ t : F, normFiber n (a - star t * t) where
  toFun x := ⟨x.val 0, Fin.tail x.val, by
    have h := product_cons (x.val 0) (Fin.tail x.val)
    rw [Fin.cons_self_tail, x.property] at h
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm)⟩
  invFun y := ⟨Fin.cons y.1 y.2.val, by rw [product_cons, y.2.property, add_sub_cancel]⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.val)
  right_inv y := by
    rcases y with ⟨t, x⟩
    rfl

/-- The counts of vectors of norm zero and one, respectively. -/
def fourNormCounts : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 => let c := fourNormCounts n; (c.1 + 3*c.2, c.2 + 3*c.1)

variable [Finite F] (card : Nat.card F = 4) (star_pow : ∀ t : F, star t = t^2)
include card star_pow

/-- All nonzero scalars of the four-element field have Hermitian norm one. -/
theorem norm_one_of_card_four {t : F} (ne : t ≠ 0) : star t * t = 1 := by
  let := Fintype.ofFinite F
  rw [star_pow, ← pow_succ]
  have h := FiniteField.pow_card_sub_one_eq_one t ne
  rwa [← Nat.card_eq_fintype_card, card] at h

theorem card_normFiber_succ (n : ℕ) (a : F) :
    Nat.card (normFiber (n+1) a) =
      Nat.card (normFiber n a) + 3 * Nat.card (normFiber n (a - 1)) := by
  classical
  let := Fintype.ofFinite F
  rw [Nat.card_congr (splitFiber n a), Nat.card_sigma,
    ← add_sum_erase _ _ (mem_univ (0 : F))]
  simp only [star_zero, zero_mul, sub_zero]
  congr 1
  rw [sum_const_nat (m := Nat.card (normFiber n (a - 1))) (fun t ht => by
    rw [norm_one_of_card_four card star_pow (mem_erase.mp ht).1])]
  rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, card]

theorem card_normFiber_four (n : ℕ) :
    Nat.card (normFiber n (0 : F)) = (fourNormCounts n).1 ∧
      Nat.card (normFiber n (1 : F)) = (fourNormCounts n).2 := by
  induction n with
  | zero =>
    simp [normFiber, hermitianProduct, fourNormCounts]
  | succ n ih =>
    have neg : -(1 : F) = 1 := by simpa using star_pow (-1)
    rw [card_normFiber_succ card star_pow, card_normFiber_succ card star_pow,
      zero_sub, neg, sub_self, ih.1, ih.2, fourNormCounts]
    exact ⟨rfl, rfl⟩

end CatLib.Unitary

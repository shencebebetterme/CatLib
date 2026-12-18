/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:20:32 +08:00
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Divided differences of monomials at a list of nodes -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeFourier
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {R A : Type*} [CommRing R] [CommRing A]

/-- Divided differences evaluated by recurrence, so repeated nodes
and specialization to positive characteristic cause no division. -/
def diff (s : ℕ → R) : ℕ → ℕ → R → R
  | 0, 0, _ => 1
  | 0, _+1, _ => 0
  | n+1, 0, x => x * diff s n 0 x
  | n+1, i+1, x => x * diff s n (i+1) x + diff s n i (s i)

theorem initial (s : ℕ → R) (x : R) (n : ℕ) : diff s n 0 x = x^n := by
  induction n with
  | zero => rw [diff,pow_zero]
  | succ n ih => rw [diff,ih,pow_succ']

theorem difference (s : ℕ → R) (x : R) (n i : ℕ) :
    diff s n i x - diff s n i (s i) = (x-s i) * diff s n (i+1) x := by
  induction n with
  | zero => cases i <;> simp [diff]
  | succ n ih =>
    cases i with
    | zero => simp only [diff];linear_combination x * ih
    | succ i => simp only [diff];linear_combination x * ih

theorem map_diff (s : ℕ → R) (x : R) (n i : ℕ) (f : R →+* A) :
    f (diff s n i x) = diff (f ∘ s) n i (f x) := by
  induction n generalizing i x with
  | zero => cases i <;> simp [diff]
  | succ n ih => cases i <;> simp [diff,ih]

theorem at_one (n i : ℕ) :
    diff (fun _ => (1:R)) n i 1 = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> simp [diff]
  | succ n ih =>
    cases i with
    | zero => simp [initial]
    | succ i => simp [diff,ih,Nat.choose_succ_succ,add_comm]

theorem moments {ι : Type*} [Fintype ι] {l : ℕ} [IsDomain R]
    (s : ℕ → R) (inj : Set.InjOn s (Set.Iio l)) (b : ι → ℕ) (v : ι → R)
    (vanish : ∀ k < l, ∑ j, s k ^ b j * v j = 0) :
    ∀ i < l, ∑ j, diff s (b j) i (s i) * v j = 0 := by
  have all (i : ℕ) (k : ℕ) (hk : k < l) (le : i ≤ k) :
      ∑ j, diff s (b j) i (s k) * v j = 0 := by
    induction i generalizing k with
    | zero => simpa only [initial] using vanish k hk
    | succ i ih =>
      have ne : s k ≠ s i := fun e => (by omega : k ≠ i)
        (inj hk (show i < l from by omega) e)
      apply (mul_eq_zero.mp (show (s k-s i)*(∑ j, diff s (b j) (i+1) (s k)*v j) = 0 from ?_)).resolve_left
        (sub_ne_zero.mpr ne)
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc,← difference,sub_mul]
      rw [Finset.sum_sub_distrib,ih k hk (by omega),ih i (by omega) le_rfl,sub_zero]
  exact fun i hi => all i i hi le_rfl

end CatLib.PrimeFourier

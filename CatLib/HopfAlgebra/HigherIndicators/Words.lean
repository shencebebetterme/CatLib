/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:57:13 +08:00
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Matrix paths and cyclic words with noncommuting entries -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
set_option backward.isDefEq.respectTransparency false

namespace Words
variable {ι R : Type*} [Semiring R] {m : ℕ}
local notation "W" => Fin m → ι

/-- The coefficient of a word is the ordered product of its letters. -/
def entry (a : Matrix ι ι R) (v w : W) : R :=
  (List.ofFn (fun i => a (v i) (w i))).prod

def left (v : W) : W := v ∘ finRotate m

def front (i : ι) (v : W) : Fin (m+1) → ι := Fin.cons i v
def back (v : W) (i : ι) : Fin (m+1) → ι := Fin.snoc v i

theorem left_front (i : ι) (v : W) : left (front i v) = back v i :=
  (Fin.snoc_eq_cons_rotate v i).symm

theorem back_front (i : ι) (v : W) (j : ι) :
    back (front i v) j = front i (back v j) := (Fin.cons_snoc_eq_snoc_cons i v j).symm

open scoped Fin.NatCast

theorem left_iterate [NeZero m] (v : W) (j : ℕ) (i : Fin m) :
    (left^[j] v) i = v (i + (j : Fin m)) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',left,Function.comp_apply,ih,finRotate_apply,Nat.cast_succ]
    congr 1
    ac_rfl

theorem left_period [NeZero m] (v : W) : left^[m] v = v := by
  funext i
  rw [left_iterate]
  simp

variable (a : Matrix ι ι R)

@[simp] theorem entry_empty (v w : Fin 0 → ι) : entry a v w = 1 := by simp [entry]

theorem entry_front (i j : ι) (v w : W) :
    entry a (front i v) (front j w) = a i j * entry a v w := by
  simp [entry,List.ofFn_succ,front]

theorem entry_back (i j : ι) (v w : W) :
    entry a (back v i) (back w j) = entry a v w * a i j := by
  unfold entry back
  rw [List.ofFn_succ']
  simp

variable [Fintype ι]

theorem sum_front {A : Type*} [AddCommMonoid A] (f : (Fin (m+1) → ι) → A) :
    ∑ v, f v = ∑ i, ∑ v : Fin m → ι, f (front i v) := by
  rw [← (Fin.consEquiv (n := m) (fun _ => ι)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem sum_diagonal (m : ℕ) : ∑ v : Fin m → ι, entry a v v = (∑ i, a i i)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_front,pow_succ',Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [entry_front,← Finset.mul_sum, ih]

variable [DecidableEq ι]

theorem paths (m : ℕ) (i j : ι) :
    ∑ v : Fin m → ι, entry a (front i v) (back v j) = (a^(m+1)) i j := by
  induction m generalizing i with
  | zero =>
    have e (v : Fin 0 → ι) : back v j = front j v := by
      funext t
      have : t = 0 := Fin.ext (by simp)
      subst t
      rfl
    simp [e,entry_front]
  | succ m ih =>
    rw [sum_front,pow_succ' a,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => by simp only [back_front,entry_front,← Finset.mul_sum,ih]

theorem sum_cyclic (m : ℕ) :
    ∑ v : Fin (m+1) → ι, entry a v (left v) = ∑ i, (a^(m+1)) i i := by
  rw [sum_front]
  simp only [left_front,paths]

end Words
end CatLib.HigherIndicator

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:07:18 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # No cancellation in a p-th power expansion at a tame parameter -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

structure OrderAt (E : Type) [Field E] where
  v : E → ℤ
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  add : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (v x) (v y) ≤ v (x+y)

namespace OrderAt
variable {E : Type} [Field E] {p n : ℕ} {x y : E} {a b : ℤ}
variable (o : OrderAt E)

def AtLeast (a : ℤ) (x : E) : Prop := x = 0 ∨ a ≤ o.v x

theorem one : o.v 1 = 0 := by
  have m := o.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at m
  omega

theorem neg (x : E) : o.v (-x) = o.v x := by
  by_cases h : x = 0
  · rw [h,neg_zero]
  have m := o.mul (-x) (-x) (neg_ne_zero.mpr h) (neg_ne_zero.mpr h)
  rw [neg_mul_neg,o.mul _ _ h h] at m
  omega

theorem pow (m : ℕ) (h : x ≠ 0) : o.v (x^m) = m * o.v x := by
  induction m with
  | zero => simp [o.one]
  | succ m ih =>
    rw [pow_succ,o.mul _ _ (pow_ne_zero _ h) h,ih,Nat.cast_succ,add_mul,one_mul]

theorem zero (a : ℤ) : o.AtLeast a 0 := .inl rfl

variable {o}

theorem AtLeast.mono (h : o.AtLeast a x) (e : b ≤ a) : o.AtLeast b x :=
  h.imp_right (e.trans ·)

theorem AtLeast.add (h : o.AtLeast a x) (k : o.AtLeast a y) : o.AtLeast a (x+y) := by
  by_cases z : x = 0
  · rwa [z,zero_add]
  by_cases t : y = 0
  · rwa [t,add_zero]
  by_cases n : x + y = 0
  · exact .inl n
  exact .inr ((le_min (h.resolve_left z) (k.resolve_left t)).trans (o.add x y z t n))

theorem AtLeast.sub (h : o.AtLeast a x) (k : o.AtLeast a y) : o.AtLeast a (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add (by simpa only [AtLeast,neg_eq_zero,o.neg] using k)

theorem AtLeast.mul (h : o.AtLeast a x) (k : o.AtLeast b y) : o.AtLeast (a+b) (x*y) := by
  by_cases z : x = 0
  · rw [z,zero_mul]; exact o.zero _
  by_cases t : y = 0
  · rw [t,mul_zero]; exact o.zero _
  exact .inr (by rw [o.mul _ _ z t]; exact add_le_add (h.resolve_left z) (k.resolve_left t))

theorem AtLeast.pow (h : o.AtLeast a x) (m : ℕ) : o.AtLeast (m*a) (x^m) := by
  induction m with
  | zero => simp [AtLeast,o.one]
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

variable (o)

theorem sum {J : Type} (s : Finset J) (f : J → E) (h : ∀ j ∈ s, o.AtLeast a (f j)) :
    o.AtLeast a (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact o.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem term {J : Type} [Fintype J] {f : J → E}
    (sep : ∀ i j, f i ≠ 0 → f j ≠ 0 → o.v (f i) = o.v (f j) → i = j)
    (h : o.AtLeast a (∑ i, f i)) (i : J) : o.AtLeast a (f i) := by
  by_contra no
  have hi : f i ≠ 0 := fun e => no (.inl e)
  let s := Finset.univ.filter (fun i => f i ≠ 0)
  obtain ⟨j,hj,m⟩ := Finset.exists_min_image s (fun i => o.v (f i))
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have nz := (Finset.mem_filter.mp hj).2
  have lt : o.v (f j) < a :=
    lt_of_le_of_lt (m i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      (lt_of_not_ge fun t => no (.inr t))
  have e : o.AtLeast (o.v (f j)+1) (∑ k ∈ Finset.univ.erase j, f k) := by
    apply o.sum
    intro k hk
    by_cases z : f k = 0
    · exact .inl z
    have ne := (Finset.mem_erase.mp hk).1
    have l := m k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
    have t := lt_of_le_of_ne l fun u => ne (sep j k nz z u).symm
    exact .inr t
  have y := (h.mono (show o.v (f j)+1 ≤ a from lt)).sub e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),add_sub_cancel_right] at y
  exact (Int.lt_irrefl _ (y.resolve_left nz))

end OrderAt

end CatLib.Frobenius.External.Companion.Evaluation

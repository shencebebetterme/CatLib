/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:01:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CupExtension

/-! # Values of cup primitives on peripheral powers

Two primitives differ by an additive character. At an element where
both cocycles vanish and the linear action is trivial the value is
invariant under conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B V K : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {α : Representation ℂ B V}

namespace InvariantForm.Primitive

variable {P : InvariantForm α} {z w : adicCocycles κ α} {b d : B → ℂ}

theorem one (h : P.Primitive z w b) : b 1 = 0 := by
  have e := h 1 1
  rw [one_mul,eval_one,map_zero,LinearMap.zero_apply,add_zero] at e
  linear_combination -e

theorem pow_right (h : P.Primitive z w b) {x : B} (hx : eval x w = 0) (n : ℕ) :
    b (x^n) = n * b x := by
  induction n with
  | zero => rw [pow_zero,h.one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,h,ih,hx,map_zero,map_zero,add_zero,Nat.cast_succ,add_mul,one_mul]

theorem conjugate (h : P.Primitive z w b) {x : B} (a : α x = 1)
    (u : eval x z = 0) (v : eval x w = 0) (g : B) : b (g*x*g⁻¹) = b x := by
  have r := h g g⁻¹
  rw [mul_inv_cancel,h.one] at r
  rw [h,h,law,u,v,map_zero,map_zero,add_zero,zero_add,map_mul,a,mul_one]
  linear_combination -r

theorem equal_pow (h : P.Primitive z w b) (k : P.Primitive z w d)
    (x : B) (n : ℕ) : b (x^n) - d (x^n) = n * (b x - d x) := by
  induction n with
  | zero => simp [h.one,k.one]
  | succ n ih =>
    rw [pow_succ,h,k,Nat.cast_succ]
    linear_combination ih

theorem last_value (h : P.Primitive z w b) (k : P.Primitive z w d)
    {I : Type} {g : I → B} (l : List I) {r : ℕ} (hr : 0 < r)
    (e : ∀ i, b (g i ^ r) = d (g i ^ r)) :
    b (l.map g).prod = d (l.map g).prod := by
  have f (i) : b (g i) = d (g i) := by
    have eq := h.equal_pow k (g i) r
    rw [e,sub_self,eq_comm,mul_eq_zero] at eq
    exact sub_eq_zero.mp (eq.resolve_left (Nat.cast_ne_zero.mpr hr.ne'))
  induction l with
  | nil => simp [h.one,k.one]
  | cons i l ih => rw [List.map_cons,List.prod_cons,h,k,f,ih]

end InvariantForm.Primitive

end CatLib.Frobenius.External.Companion

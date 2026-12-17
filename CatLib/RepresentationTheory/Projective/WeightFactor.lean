/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:38:03 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantWeight
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Paired products in a central section

Write a product of conjugates in some order and also in reverse order.
On changing the order, the two products acquire inverse character
factors. Keeping both avoids choosing a square root in the coefficient
field. This is useful in the odd-order coprime correspondence.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

/-- Left multiplication by an element of A of prescribed weight. -/
def WeightFactor (A : Subgroup E) (χ : E → kˣ) (x y : E) (c : kˣ) : Prop :=
  ∃ a ∈ A, χ a = c ∧ x = a * y

namespace WeightFactor

theorem refl (w : InvariantWeight G A χ) (x : E) : WeightFactor A χ x x 1 :=
  ⟨1, A.one_mem, w.one, (one_mul _).symm⟩

theorem trans {x y z : E} {c d : kˣ} (h : WeightFactor A χ x y c)
    (h' : WeightFactor A χ y z d) (w : InvariantWeight G A χ) :
    WeightFactor A χ x z (c*d) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := h'
  exact ⟨_, A.mul_mem ha hb, w.mul ha hb, (mul_assoc _ _ _).symm⟩

theorem mul {x y z t : E} {c d : kˣ} (h : WeightFactor A χ x y c)
    (h' : WeightFactor A χ z t d) (w : InvariantWeight G A χ) (hy : y ∈ G) :
    WeightFactor A χ (x*z) (y*t) (c*d) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := h'
  have hit := w.conj_mem hy hb
  exact ⟨_, A.mul_mem ha hit, by rw [w.mul ha hit, w.invariant hy hb],
    by simp [conj_apply, mul_assoc]⟩

theorem swap {x y : E} (mem : ⁅x,y⁆ ∈ A) :
    WeightFactor A χ (x*y) (y*x) (χ ⁅x,y⁆) :=
  ⟨_, mem, rfl, by simp [commutatorElement_def, mul_assoc]⟩

theorem val {x y : E} {c : kˣ} (h : WeightFactor A χ x y c) (w : InvariantWeight G A χ)
    (hy : y ∈ A) : χ x = c * χ y := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  exact w.mul ha hy

end WeightFactor

namespace InvariantWeight
variable (w : InvariantWeight G A χ)
include w

/-- The discrepancy on the reversed product is the inverse of that
on the forward product. -/
theorem perm_factors (bg : B ≤ G) (ab : ⁅B,B⁆ ≤ A)
    {l m : List B} (perm : l.Perm m) :
    ∃ c, WeightFactor A χ l.prod.val m.prod.val c ∧
      WeightFactor A χ l.reverse.prod.val m.reverse.prod.val c⁻¹ := by
  induction perm with
  | nil => exact ⟨1, WeightFactor.refl w _, by rw [inv_one]; exact WeightFactor.refl w _⟩
  | @cons x l m _ ih =>
    obtain ⟨c, h, r⟩ := ih
    refine ⟨c, ?_, ?_⟩
    · simpa only [List.prod_cons, Subgroup.coe_mul, one_mul] using
        (WeightFactor.refl w x.val).mul h w (bg x.property)
    · simpa only [List.reverse_cons, List.prod_append, List.prod_singleton, Subgroup.coe_mul,
        mul_one] using r.mul (WeightFactor.refl w x.val) w (bg m.reverse.prod.property)
  | swap x y l =>
    have hit := ab (commutator_mem_commutator y.property x.property)
    refine ⟨χ ⁅y.val, x.val⁆, ?_, ?_⟩
    · simpa only [List.prod_cons, Subgroup.coe_mul, mul_one, ← mul_assoc] using
        (WeightFactor.swap (χ := χ) hit).mul (WeightFactor.refl w l.prod.val) w
          (G.mul_mem (bg x.property) (bg y.property))
    · rw [← w.inv hit, commutatorElement_inv]
      have e := ab (commutator_mem_commutator x.property y.property)
      simpa only [List.reverse_cons, List.prod_append, List.prod_singleton, Subgroup.coe_mul,
        one_mul, mul_assoc] using (WeightFactor.refl w l.reverse.prod.val).mul
        (WeightFactor.swap (χ := χ) e) w (bg l.reverse.prod.property)
  | trans _ _ ih ij =>
    obtain ⟨c, h, r⟩ := ih
    obtain ⟨d, h', r'⟩ := ij
    exact ⟨c*d, h.trans h' w, by rw [mul_inv]; exact r.trans r' w⟩

end InvariantWeight
end CatLib.ProjectiveRep

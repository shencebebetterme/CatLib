/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:46:33 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Complex
public import CatLib.Algebra.Cosimplicial.Tangent.Kernel


/-! # The infinitesimal cocycle equation and based gauges

No commutation bound is needed to linearize at the identity. The gauge
is required to reduce to the identity, as are the cocycles.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (E : CosimplicialObject (AlgCat.{u} R)) {n : ℕ}

theorem product_exp (is : List (Fin (n+2))) (x : E.obj ⦋n⦌) :
    product (units (extend E)) is (exp E x) = exp E (sum E n is x) := by
  induction is with
  | nil => exact (exp_zero E).symm
  | cons i is ih =>
    change (units (extend E)).map (δ i) (exp E x) *
      product (units (extend E)) is (exp E x) = exp E (E.map (δ i) x + sum E n is x)
    rw [ih, map_exp, exp_add]

theorem cycle_exp (x : E.obj ⦋n⦌) :
    Cycle (units (extend E)) (exp E x) ↔ d E n x = 0 := by
  rw [Cycle, product_exp, product_exp, (exp_injective E).eq_iff, d_eq, sub_eq_zero]

/-- An actual multiplicative cocycle reducing to the identity. -/
abbrev Infinitesimal (n : ℕ) :=
  {a : (units (extend E)).obj ⦋n⦌ // Cycle (units (extend E)) a ∧ (reduce E).app _ a = 1}

/-- Infinitesimal cocycles are precisely additive cocycles. -/
def cocycleEquiv (n : ℕ) : Z E n ≃ Infinitesimal E n where
  toFun x := ⟨exp E x.val, (cycle_exp E x.val).mpr x.property, reduce_exp E _⟩
  invFun a := ⟨coeff E a.val, (cycle_exp E _).mp (by rw [exp_coeff E a.property.2]; exact a.property.1)⟩
  left_inv x := rfl
  right_inv a := Subtype.ext (exp_coeff E a.property.2)

/-- The equation uses a gauge reducing to 1. -/
def Based (a b : Infinitesimal E (n+1)) : Prop :=
  ∃ c : (units (extend E)).obj ⦋n⦌, (reduce E).app _ c = 1 ∧
    product (units (extend E)) (evens n) c * a.val =
      b.val * product (units (extend E)) (odds n) c

theorem gauge_exp (x y : E.obj ⦋n+1⦌) (z : E.obj ⦋n⦌) :
    product (units (extend E)) (evens n) (exp E z) * exp E x =
      exp E y * product (units (extend E)) (odds n) (exp E z) ↔ d E n z = y - x := by
  rw [product_exp, product_exp, ← exp_add, ← exp_add, (exp_injective E).eq_iff, d_eq,
    sub_eq_sub_iff_add_eq_add]

theorem based_iff (x y : Z E (n+1)) :
    Based E (cocycleEquiv E _ x) (cocycleEquiv E _ y) ↔ cls E _ x = cls E _ y := by
  rw [cls_eq]
  constructor
  · rintro ⟨c,hc,e⟩
    refine ⟨coeff E c, (gauge_exp E _ _ _).mp ?_⟩
    rw [exp_coeff E hc]
    exact e
  · rintro ⟨z,e⟩
    exact ⟨exp E z, reduce_exp E z, (gauge_exp E _ _ _).mpr e⟩

/-- For gauges and cocycles reducing to 1, the two orders give the same answer. -/
theorem based_iff_printed (a b : Infinitesimal E (n+1)) :
    Based E a b ↔ ∃ c : (units (extend E)).obj ⦋n⦌, (reduce E).app _ c = 1 ∧
      a.val * product (units (extend E)) (evens n) c =
        product (units (extend E)) (odds n) c * b.val := by
  refine exists_congr fun c => and_congr_right fun h => ?_
  rw [← exp_coeff E h, ← exp_coeff E a.property.2, ← exp_coeff E b.property.2,
    product_exp, product_exp, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
    add_comm (sum E n (evens n) _), add_comm (sum E n (odds n) _)]

/-- The class of the infinitesimal coefficient. -/
def tangentClass (a : Infinitesimal E n) : H E n :=
  cls E n ((cocycleEquiv E n).symm a)

@[simp] theorem tangentClass_exp (z : Z E n) :
    tangentClass E (cocycleEquiv E n z) = cls E n z := rfl

theorem tangentClass_eq (a b : Infinitesimal E (n+1)) :
    tangentClass E a = tangentClass E b ↔ Based E a b := by
  obtain ⟨x,rfl⟩ := (cocycleEquiv E _).surjective a
  obtain ⟨y,rfl⟩ := (cocycleEquiv E _).surjective b
  exact (based_iff E x y).symm

theorem tangentClass_surjective (n : ℕ) : Function.Surjective (tangentClass E (n := n)) :=
  (cls_surjective E n).comp (cocycleEquiv E n).symm.surjective

/-- Based gauge equivalence, with no commutativity assumption. -/
def basedSetoid (n : ℕ) : Setoid (Infinitesimal E (n+1)) where
  r := Based E
  iseqv := {
    refl := fun a => (tangentClass_eq E a a).mp rfl
    symm := fun e => (tangentClass_eq E _ _).mp ((tangentClass_eq E _ _).mpr e).symm
    trans := fun e g => (tangentClass_eq E _ _).mp (((tangentClass_eq E _ _).mpr e).trans
      ((tangentClass_eq E _ _).mpr g)) }

end CatLib.Cosimplicial.Tangent

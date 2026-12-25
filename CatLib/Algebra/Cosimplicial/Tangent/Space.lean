/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:47:27 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Based


/-! # Linearity of the comparison for based deformations

Multiplication of infinitesimal cocycles induces addition. The base
change ε ↦ rε induces scalar multiplication. These formulas specify the
module operations on the actual gauge quotient.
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

/-- Tangent space with a fixed trivialization after reduction, in degree n+1. -/
def Space (n : ℕ) := Quotient (basedSetoid E n)

/-- The class of a deformation with respect to gauges reducing to 1. -/
def of (a : Infinitesimal E (n+1)) : Space E n := Quotient.mk _ a

theorem of_eq (a b : Infinitesimal E (n+1)) : of E a = of E b ↔ Based E a b :=
  Quotient.eq

theorem of_surjective (n : ℕ) : Function.Surjective (of E (n := n)) :=
  Quotient.mk_surjective

/-- The coefficient of ε gives a bijection on based gauge classes. -/
def spaceEquiv (n : ℕ) : Space E n ≃ H E (n+1) :=
  Equiv.ofBijective (Quotient.lift (tangentClass E) (fun a b => (tangentClass_eq E a b).mpr)) (by
    constructor
    · intro a b e
      obtain ⟨x,rfl⟩ := of_surjective E n a
      obtain ⟨y,rfl⟩ := of_surjective E n b
      exact (of_eq E _ _).mpr ((tangentClass_eq E _ _).mp e)
    · intro t
      obtain ⟨a,rfl⟩ := tangentClass_surjective E (n+1) t
      exact ⟨of E a,rfl⟩)

instance (n : ℕ) : AddCommGroup (Space E n) := (spaceEquiv E n).addCommGroup

instance (n : ℕ) : Module R (Space E n) := AddEquiv.module R (spaceEquiv E n).addEquiv

/-- The linear isomorphism in Proposition 4 with based gauges. -/
def linearEquiv (n : ℕ) : Space E n ≃ₗ[R] H E (n+1) :=
  AddEquiv.linearEquiv R (spaceEquiv E n).addEquiv

theorem linearEquiv_of (a : Infinitesimal E (n+1)) :
    linearEquiv E n (of E a) = tangentClass E a := rfl

theorem linearEquiv_exp (z : Z E (n+1)) :
    linearEquiv E n (of E (cocycleEquiv E (n+1) z)) = cls E _ z := rfl

/-- Multiplication on representatives. -/
def multiply (a b : Infinitesimal E n) : Infinitesimal E n :=
  cocycleEquiv E _ ((cocycleEquiv E _).symm a + (cocycleEquiv E _).symm b)

@[simp] theorem multiply_val (a b : Infinitesimal E n) :
    (multiply E a b).val = a.val * b.val := by
  change exp E (coeff E a.val + coeff E b.val) = _
  rw [exp_add, exp_coeff E a.property.2, exp_coeff E b.property.2]

theorem of_add (a b : Infinitesimal E (n+1)) :
    of E (multiply E a b) = of E a + of E b := by
  apply (linearEquiv E n).injective
  rw [map_add, multiply, linearEquiv_exp, map_add]
  rfl

/-- Change of parameter on representatives. -/
def rescale (r : R) (a : Infinitesimal E n) : Infinitesimal E n :=
  ⟨(scale E r).app _ a.val, map_cycle _ a.property.1, by rw [reduce_scale, a.property.2]⟩

theorem of_smul (r : R) (a : Infinitesimal E (n+1)) :
    of E (rescale E r a) = r • of E a := by
  obtain ⟨x,rfl⟩ := (cocycleEquiv E _).surjective a
  have e : rescale E r (cocycleEquiv E _ x) = cocycleEquiv E _ (r • x) :=
    Subtype.ext (scale_exp E r x.val)
  apply (linearEquiv E n).injective
  rw [e, map_smul (linearEquiv E n), linearEquiv_exp, linearEquiv_exp, map_smul (cls E _)]

end CatLib.Cosimplicial.Tangent

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:50:47 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Residual


/-! # The fibre over the undeformed class

Every class in the fibre has a representative reducing to the identity:
lift the gauge trivializing its reduction. Different trivializations can
yield different cohomology classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)} {m n : ℕ}
  (h : CommutativeTo n E) (t : m ≤ n)

/-- Reduction on the full set of gauge classes. -/
def reduction : Cohomology (unitBound h) t → Cohomology (CommutativeTo.units h) t :=
  classMap (reduce E) (unitBound h) (CommutativeTo.units h) t t

/-- The set-theoretic fibre over the identity class. -/
abbrev Fibre := {x // reduction h t x = 1}

/-- Forget that the representative has a chosen trivial reduction. -/
def forget (a : Infinitesimal E (m+1)) : Fibre h t :=
  ⟨classOf (unitBound h) t ⟨a.val,a.property.1⟩,
    congrArg (classOf (CommutativeTo.units h) t) (Subtype.ext a.property.2)⟩

theorem forget_eq (a b : Infinitesimal E (m+1)) :
    forget h t a = forget h t b ↔ Gauge (units (extend E)) a.val b.val :=
  Subtype.val_inj.symm.trans (classOf_eq (unitBound h) t _ _)

theorem forget_surjective : Function.Surjective (forget h t) := by
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := classOf_surjective (unitBound h) t x
  change classOf (CommutativeTo.units h) t
    ⟨(reduce E).app _ a.val, map_cycle _ a.property⟩ =
      classOf (CommutativeTo.units h) t ⟨1, cycle_one _ _⟩ at hx
  obtain ⟨c,e⟩ := (classOf_eq (CommutativeTo.units h) t _ _).mp hx
  change product (units E) (evens m) c * (reduce E).app _ a.val =
    1 * product (units E) (odds m) c at e
  rw [one_mul] at e
  let b := product (units (extend E)) (evens m) ((lift E).app _ c) * a.val *
    (product (units (extend E)) (odds m) ((lift E).app _ c))⁻¹
  have g : Gauge (units (extend E)) a.val b :=
    ⟨(lift E).app _ c, by unfold b; rw [inv_mul_cancel_right]⟩
  have z := gauge_cycle (unitBound h) t a.property g
  have hb : (reduce E).app _ b = 1 := by
    unfold b
    rw [map_mul, map_inv, map_mul, map_product, map_product, reduce_lift, e, mul_inv_cancel]
  exact ⟨⟨b,z,hb⟩, Subtype.ext ((classOf_eq (unitBound h) t a ⟨b,z⟩).mpr g).symm⟩

/-- The natural map to the full fibre. -/
def compare : H E (m+1) → Fibre h t := fun x =>
  forget h t (tangentClass_surjective E _ x).choose

theorem compare_of (a : Infinitesimal E (m+1)) :
    compare h t (tangentClass E a) = forget h t a := by
  unfold compare
  have e := (tangentClass_surjective E _ (tangentClass E a)).choose_spec
  obtain ⟨c,_,hc⟩ := (tangentClass_eq E _ _).mp e
  exact (forget_eq h t _ a).mpr ⟨c,hc⟩

theorem compare_cls (x : Z E (m+1)) :
    compare h t (cls E _ x) = forget h t (cocycleEquiv E _ x) :=
  compare_of h t (cocycleEquiv E _ x)

theorem compare_surjective : Function.Surjective (compare h t) := by
  intro x
  obtain ⟨a,rfl⟩ := forget_surjective h t x
  exact ⟨_, compare_of h t a⟩

end CatLib.Cosimplicial.Tangent

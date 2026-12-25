/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:55:36 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.CocycleProduct
public import Mathlib.LinearAlgebra.Isomorphisms


/-! # The graded algebra on tangent cohomology

The induced multiplication is bilinear over the ground ring, associative
for every identification of the total degree, and unital.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (E : CosimplicialObject (AlgCat.{u} R)) {m n k a b c : ℕ}

/-- Descend in the second variable. -/
def cupRight (e : m+n=k) (x : Z E m) : H E n →ₗ[R] H E k :=
  (cls E n).liftOfSurjective (cls_surjective E n)
    ⟨(cls E k).comp (cupZ E e x), fun y => cupZ_right E e x y⟩

theorem cupRight_cls (e : m+n=k) (x : Z E m) (y : Z E n) :
    cupRight E e x (cls E n y) = cls E k (cupZ E e x y) := by
  rw [cupRight, LinearMap.equivOfSurjective_apply]
  rfl

def fromCycles (e : m+n=k) : Z E m →ₗ[R] H E n →ₗ[R] H E k where
  toFun := cupRight E e
  map_add' x y := by
    apply LinearMap.ext
    intro t
    obtain ⟨z,rfl⟩ := cls_surjective E n t
    rw [LinearMap.add_apply, cupRight_cls, cupRight_cls, cupRight_cls, map_add, LinearMap.add_apply,
      map_add]
  map_smul' r x := by
    apply LinearMap.ext
    intro t
    obtain ⟨z,rfl⟩ := cls_surjective E n t
    rw [RingHom.id_apply, LinearMap.smul_apply, cupRight_cls, cupRight_cls, map_smul,
      LinearMap.smul_apply, map_smul]

/-- The cohomology product. -/
def cupH (e : m+n=k) : H E m →ₗ[R] H E n →ₗ[R] H E k :=
  (cls E m).liftOfSurjective (cls_surjective E m)
    ⟨fromCycles E e, fun x h => by
      apply LinearMap.ext
      intro t
      obtain ⟨z,rfl⟩ := cls_surjective E n t
      exact (cupRight_cls E e x z).trans (cupZ_left E e x z h)⟩

theorem cupH_cls (e : m+n=k) (x : Z E m) (y : Z E n) :
    cupH E e (cls E m x) (cls E n y) = cls E k (cupZ E e x y) := by
  rw [cupH, LinearMap.equivOfSurjective_apply]
  exact cupRight_cls E e x y

theorem cupH_assoc (ab : a+b=m) (bc : b+c=n) (mc : m+c=k) (an : a+n=k)
    (x : H E a) (y : H E b) (z : H E c) :
    cupH E mc (cupH E ab x y) z = cupH E an x (cupH E bc y z) := by
  obtain ⟨x,rfl⟩ := cls_surjective E _ x
  obtain ⟨y,rfl⟩ := cls_surjective E _ y
  obtain ⟨z,rfl⟩ := cls_surjective E _ z
  rw [cupH_cls, cupH_cls, cupH_cls, cupH_cls]
  exact congrArg (cls E _) (Subtype.ext (cup_assoc E ab bc mc an x.val y.val z.val))

def unitZ : Z E 0 := ⟨1, by
  change d E 0 1 = 0
  rw [d_zero, map_one, map_one, sub_self]⟩

/-- The class of 1. -/
def unitH : H E 0 := cls E 0 (unitZ E)

theorem cupH_one (x : H E m) : cupH E (Nat.add_zero m) x (unitH E) = x := by
  obtain ⟨x,rfl⟩ := cls_surjective E _ x
  rw [unitH, cupH_cls]
  exact congrArg (cls E _) (Subtype.ext (cup_one E x.val))

theorem one_cupH (x : H E m) : cupH E (Nat.zero_add m) (unitH E) x = x := by
  obtain ⟨x,rfl⟩ := cls_surjective E _ x
  rw [unitH, cupH_cls]
  exact congrArg (cls E _) (Subtype.ext (one_cup E x.val))

end CatLib.Cosimplicial.Tangent

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:18:59 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.AlgebraIso


/-! # Cohomology with a change of coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace AlgebraIso

variable {E : CosimplicialObject (AlgCat.{u} R)} {B : CosimplicialObject (AlgCat.{v} R)}
  (e : AlgebraIso E B) {m n k : ℕ}

theorem boundary (x : Z E n) (h : cls E n x = 0) : cls B n (e.cycles n x) = 0 := by
  cases n with
  | zero =>
    rw [cls_zero] at h ⊢
    rw [cycles_val, h, map_zero]
  | succ n =>
    rw [cls_succ] at h ⊢
    obtain ⟨b,hb⟩ := h
    exact ⟨e.app _ b, by rw [cycles_val, e.differential, hb]⟩

/-- The map on cohomology. -/
def map (n : ℕ) : H E n →ₗ[R] H B n :=
  (cls E n).liftOfSurjective (cls_surjective E n)
    ⟨(cls B n).comp (e.cycles n).toLinearMap, fun x => e.boundary x⟩

theorem map_cls (x : Z E n) : e.map n (cls E n x) = cls B n (e.cycles n x) := by
  rw [map, LinearMap.equivOfSurjective_apply]
  rfl

/-- Cohomology, independently of the universe of the cochain algebras. -/
def cohomology (n : ℕ) : H E n ≃ₗ[R] H B n where
  toLinearMap := e.map n
  invFun := e.symm.map n
  left_inv x := by
    obtain ⟨a,rfl⟩ := cls_surjective E n x
    change e.symm.map n (e.map n (cls E n a)) = _
    rw [map_cls, map_cls]
    exact congrArg (cls E _) (Subtype.ext (AlgEquiv.symm_apply_apply (e.app _) a.val))
  right_inv x := by
    obtain ⟨a,rfl⟩ := cls_surjective B n x
    change e.map n (e.symm.map n (cls B n a)) = _
    rw [map_cls, map_cls]
    exact congrArg (cls B _) (Subtype.ext (AlgEquiv.apply_symm_apply (e.app _) a.val))

theorem cohomology_cls (x : Z E n) : e.cohomology n (cls E n x) = cls B n (e.cycles n x) :=
  e.map_cls x

theorem cohomology_one : e.cohomology 0 (unitH E) = unitH B :=
  (e.cohomology_cls _).trans (congrArg (cls B _) (Subtype.ext (map_one (e.app _))))

theorem cohomology_cup (p : m+n=k) (x : H E m) (y : H E n) :
    e.cohomology k (cupH E p x y) = cupH B p (e.cohomology m x) (e.cohomology n y) := by
  obtain ⟨a,rfl⟩ := cls_surjective E _ x
  obtain ⟨b,rfl⟩ := cls_surjective E _ y
  rw [cupH_cls, cohomology_cls, cohomology_cls, cohomology_cls, cupH_cls]
  exact congrArg (cls B k) (Subtype.ext (e.product p a.val b.val).symm)

end AlgebraIso

end CatLib.Cosimplicial.Tangent

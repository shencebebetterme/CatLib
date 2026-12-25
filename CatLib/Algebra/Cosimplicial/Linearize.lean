/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:38:07 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Map
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Passage from groups to units of their group algebras

Linearization preserves the linking hypothesis and reflects the cycle
equation. This allows tests directly on cosimplicial groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

open MonoidAlgebra

variable (k : Type) [CommRing k]

/-- The group algebra functor. -/
def groupRing : GrpCat.{u} ⥤ AlgCat.{u} k where
  obj G := AlgCat.of k (MonoidAlgebra k G)
  map f := AlgCat.ofHom (mapDomainAlgHom k k f.hom)
  map_id G := by
    apply AlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change mapDomain (GrpCat.Hom.hom (𝟙 G)) x = x
    induction x using induction_linear with
    | zero => rw [mapDomain_zero]
    | add x y hx hy => rw [mapDomain_add, hx, hy]
    | single m r => rw [mapDomain_single]; rfl
  map_comp f g := by
    apply AlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change mapDomain (GrpCat.Hom.hom (f ≫ g)) x = mapDomain g.hom (mapDomain f.hom x)
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, hx, hy, mapDomain_add, mapDomain_add]
    | single m r => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl

theorem groupRing_single {G H : GrpCat.{u}} (f : G ⟶ H) (x : G) (r : k) :
    (groupRing k).map f (single x r) = single (f x) r := mapDomain_single

variable {A : CosimplicialObject GrpCat.{u}} {n : ℕ}

theorem linearize (h : GroupCommutativeTo n A) : CommutativeTo n (A ⋙ groupRing k) := by
  intro I K f g e x y
  change Commute ((groupRing k).map (A.map f) x) ((groupRing k).map (A.map g) y)
  change MonoidAlgebra k (A.obj I) at x y
  induction x using induction_linear with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | single a r =>
    induction y using induction_linear with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add c d hc hd => rw [map_add]; exact hc.add_right hd
    | single c s =>
      rw [groupRing_single, groupRing_single]
      exact single_commute_single (h _ _ e a c) (Commute.all r s)

/-- Each element defines a unit supported on that element. -/
def basisUnits (A : CosimplicialObject GrpCat.{u}) : A ⟶ units (A ⋙ groupRing k) where
  app I := GrpCat.ofHom (MonoidAlgebra.of k (A.obj I)).toHomUnits
  naturality I J f := by
    ext x
    apply Units.ext
    exact (groupRing_single k (A.map f) x 1).symm

theorem basisUnits_injective [Nontrivial k] (A : CosimplicialObject GrpCat.{u})
    (I : SimplexCategory) : Function.Injective ((basisUnits k A).app I) :=
  fun _ _ e => MonoidAlgebra.of_injective (R := k) (congrArg Units.val e)

end CatLib.Cosimplicial

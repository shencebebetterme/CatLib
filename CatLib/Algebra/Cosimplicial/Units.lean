/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:16:27 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Linking
public import Mathlib.Algebra.Category.Grp.Adjunctions

/-! # Units of a cosimplicial algebra

The linking bound on the algebra passes directly to units.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (R) in
/-- Multiplicative monoid of an algebra. -/
def multiplicative : AlgCat.{u} R ⥤ MonCat.{u} where
  obj A := MonCat.of A
  map f := MonCat.ofHom (f.hom.toRingHom.toMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cosimplicial group of units. -/
abbrev units (E : CosimplicialObject (AlgCat.{u} R)) : CosimplicialObject GrpCat.{u} :=
  E ⋙ multiplicative R ⋙ MonCat.units

variable {E : CosimplicialObject (AlgCat.{u} R)} {n : ℕ}

theorem units_map {I J : SimplexCategory} (f : I ⟶ J) (x : (E.obj I)ˣ) :
    ((units E).map f x : (E.obj J)ˣ).val = E.map f x.val := rfl

theorem CommutativeTo.units (h : CommutativeTo n E) : GroupCommutativeTo n (units E) :=
  fun f g e x y => Units.ext (h f g e x.val y.val).eq

end CatLib.Cosimplicial

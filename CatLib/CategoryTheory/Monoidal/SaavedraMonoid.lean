/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:46:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GentleAction
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Category.Cat

/-! # Saavedra monoids and ordinary monoid objects

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
Proposition 4.5. The isomorphism with Mathlib's category of monoid objects
preserves the underlying object, multiplication, unit and every morphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- An associative multiplication with a gentle semigroup map from the unit. -/
structure SaavedraMonoid (C : Type*) [Category* C] [MonoidalCategory C] where
  X : C
  m : X ⊗ X ⟶ X
  e : 𝟙_ C ⟶ X
  assoc : m ▷ X ≫ m = (α_ X X X).hom ≫ X ◁ m ≫ m
  gentle : GentleUnit m e

namespace SaavedraMonoid
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Kock 4.6. Maps preserve the two specified arrows. -/
structure Hom (M N : SaavedraMonoid C) where
  hom : M.X ⟶ N.X
  one : M.e ≫ hom = N.e
  mul : M.m ≫ hom = (hom ⊗ₘ hom) ≫ N.m

@[ext] theorem Hom.ext {M N : SaavedraMonoid C} {f g : M.Hom N} (h : f.hom = g.hom) :
    f = g := by cases f; cases g; congr

instance : Category (SaavedraMonoid C) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.comp_id _, by rw [Category.comp_id, id_tensorHom_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.one, g.one], by
    rw [← Category.assoc, f.mul, Category.assoc, g.mul, ← Category.assoc, tensorHom_comp_tensorHom]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The ordinary monoid object recovered by cancellation. -/
def toMon (M : SaavedraMonoid C) : Mon C where
  X := M.X
  mon := {
    one := M.e
    mul := M.m
    one_mul := (M.gentle.unit_laws M.assoc).1
    mul_one := (M.gentle.unit_laws M.assoc).2
    mul_assoc := M.assoc }

/-- Every ordinary unit is gentle. -/
def ofMon (M : Mon C) : SaavedraMonoid C where
  X := M.X
  m := MonObj.mul
  e := MonObj.one
  assoc := MonObj.mul_assoc M.X
  gentle := .of_unit_laws (MonObj.one_mul M.X) (MonObj.mul_one M.X)

variable (C)

/-- Recover the ordinary unit laws without changing the maps. -/
def toMonFunctor : SaavedraMonoid C ⥤ Mon C where
  obj := toMon
  map f := { hom := f.hom, isMonHom_hom := ⟨f.one, f.mul⟩ }

/-- Pass to the gentle unit without changing the maps. -/
def ofMonFunctor : Mon C ⥤ SaavedraMonoid C where
  obj := ofMon
  map f := ⟨f.hom, IsMonHom.one_hom f.hom, IsMonHom.mul_hom f.hom⟩

/-- Kock 4.5, as an isomorphism in `Cat`. -/
def categoryIso : Cat.of (SaavedraMonoid C) ≅ Cat.of (Mon C) where
  hom := (toMonFunctor C).toCatHom
  inv := (ofMonFunctor C).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

end SaavedraMonoid
end CatLib

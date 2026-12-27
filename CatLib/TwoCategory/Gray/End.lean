/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:58:37 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # The monoidal functor on endomorphisms of an object

The compositor of a pseudofunctor goes from the image of a composite
to the composite of images. Its inverse is the tensorator in Mathlib's
monoidal convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe w v u w' v' u'
variable {B : Type u} [Bicategory.{w,v} B] {D : Type u'} [Bicategory.{w',v'} D]
  (F : B ⥤ᵖ D) (X : B)

/-- Restrict `F` to `End(X) ⥤ End(F X)`. -/
def onEnd : EndMonoidal X ⥤ EndMonoidal (F.obj X) :=
  F.toPrelaxFunctor.mapFunctor X X

/-- The monoidal structure on `onEnd F X` has tensorator
`(F.mapComp f g).inv` and unit `(F.mapId X).inv`. -/
def onEndCoreMonoidal : (onEnd F X).CoreMonoidal := {
  εIso := (F.mapId X).symm
  μIso := fun f g => (F.mapComp f g).symm
  μIso_hom_natural_left := fun {f g} η h => by
    change (F.map₂ η ▷ F.map h) ≫ (F.mapComp g h).inv =
      (F.mapComp f h).inv ≫ F.map₂ (η ▷ h)
    rw [F.map₂_whisker_right, Iso.inv_hom_id_assoc]
  μIso_hom_natural_right := fun {f g} h η => by
    change F.map h ◁ F.map₂ η ≫ (F.mapComp h g).inv =
      (F.mapComp h f).inv ≫ F.map₂ (h ◁ η)
    rw [F.map₂_whisker_left, Iso.inv_hom_id_assoc]
  associativity := fun f g h => by
    change (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv ≫
      F.map₂ (α_ f g h).hom = (α_ (F.map f) (F.map g) (F.map h)).hom ≫
      F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv
    rw [F.map₂_associator, Iso.inv_hom_id_assoc, ← Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  left_unitality := fun f => by
    change (λ_ (F.map f)).hom = (F.mapId X).inv ▷ F.map f ≫
      (F.mapComp (𝟙 X) f).inv ≫ F.map₂ (λ_ f).hom
    rw [F.map₂_left_unitor, Iso.inv_hom_id_assoc, ← Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  right_unitality := fun f => by
    change (ρ_ (F.map f)).hom = F.map f ◁ (F.mapId X).inv ≫
      (F.mapComp f (𝟙 X)).inv ≫ F.map₂ (ρ_ f).hom
    rw [F.map₂_right_unitor, Iso.inv_hom_id_assoc, ← Category.assoc, ← whiskerLeft_comp,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp] }

instance : (onEnd F X).Monoidal := (onEndCoreMonoidal F X).toMonoidal

@[simp] theorem onEnd_μ (f g : X ⟶ X) :
    Functor.LaxMonoidal.μ (onEnd F X) f g = (F.mapComp f g).inv := rfl

@[simp] theorem onEnd_ε :
    Functor.LaxMonoidal.ε (onEnd F X) = (F.mapId X).inv := rfl

end CatLib.TwoCategory.Gray

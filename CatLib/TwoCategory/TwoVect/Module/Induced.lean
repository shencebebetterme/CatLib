/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:57:52 +08:00
-/
module

public import CatLib.TwoCategory.Biequivalence
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-! # Inducing a bicategory along an object map

Given `f : X → B`, one can use the hom categories of `B` between
the images of the elements of `X`. This applies to presentations of
modules by their action on pure tensors.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
universe w v
variable {X B : Type*} [Bicategory.{w,v} B] (f : X → B)

/-- The induced bicategory with hom categories `f x ⟶ f y`. -/
@[instance_reducible] def inducedBicategory : Bicategory.{w,v} X where
  Hom x y := f x ⟶ f y
  id x := 𝟙 (f x)
  comp g h := g ≫ h
  homCategory x y := Bicategory.homCategory (f x) (f y)
  whiskerLeft g _ _ η := g ◁ η
  whiskerRight η h := η ▷ h
  associator g h i := α_ g h i
  leftUnitor g := λ_ g
  rightUnitor g := ρ_ g
  whiskerLeft_id := Bicategory.whiskerLeft_id
  whiskerLeft_comp := Bicategory.whiskerLeft_comp
  id_whiskerLeft := Bicategory.id_whiskerLeft
  comp_whiskerLeft := Bicategory.comp_whiskerLeft
  id_whiskerRight := Bicategory.id_whiskerRight
  comp_whiskerRight := Bicategory.comp_whiskerRight
  whiskerRight_id := Bicategory.whiskerRight_id
  whiskerRight_comp := Bicategory.whiskerRight_comp
  whisker_assoc := Bicategory.whisker_assoc
  whisker_exchange := Bicategory.whisker_exchange
  pentagon := Bicategory.pentagon
  triangle := Bicategory.triangle

/-- The object map is a strict pseudofunctor acting identically on each hom category. -/
def inducedProjection : letI := inducedBicategory f; StrictPseudofunctor X B := by
  letI := inducedBicategory f
  exact StrictPseudofunctor.mk' {
    obj := f
    map := fun g => g
    map₂ := fun η => η
    map₂_id := fun _ => rfl
    map₂_comp := fun _ _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_left_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_right_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_associator := by
      intros
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }

end CatLib.TwoCategory

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:10:24 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Unitary.Star
public import CatLib.TwoCategory.Biequivalence
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-! # The locally equivalent forgetful pseudofunctor

The inclusion of unitary module functors is an equivalence on each hom
category. Its comparison maps are identities because all composition
and whiskering operations are those of the underlying module functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.UnitaryModCat
open CategoryTheory MonoidalCategory Unitary.Modules
open scoped Bicategory
universe v u t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable (C : Type t) [Category.{v} C] [UFC C]

/-- Forget the chosen adjoints on objects and the unitarity conditions on 1-cells. -/
def forget : StrictPseudofunctor (UnitaryModCat.{v,u} C) (ModCat.{v,u} ℂ C) :=
  StrictPseudofunctor.mk' {
    obj := base
    map := down
    map₂ := image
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

variable {C} (M N : UnitaryModCat.{v,u} C)

@[simp] theorem forget_obj : (forget C).obj M = M.base := rfl

@[simp] theorem forget_map (F : M ⟶ N) : (forget C).map F = down F := rfl

@[simp] theorem forget_map₂ {F G : M ⟶ N} (a : F ⟶ G) :
    (forget C).map₂ a = image a := rfl

instance mapFunctor_isEquivalence :
    ((forget C).toPseudofunctor.mapFunctor M N).IsEquivalence :=
  inferInstanceAs (forgetHom M N).IsEquivalence

instance mapFunctor_additive :
    ((forget C).toPseudofunctor.mapFunctor M N).Additive :=
  { map_add := by intros; rfl }

instance mapFunctor_linear :
    ((forget C).toPseudofunctor.mapFunctor M N).Linear ℂ :=
  { map_smul := by intros; rfl }

end CatLib.TwoCategory.UnitaryModCat

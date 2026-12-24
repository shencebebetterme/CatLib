/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:56:56 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.BraidedTranslation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The braided left module category of FGS Remark 3.7
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}

/-- Equation (29), including pentagon and unit laws.
This action is local to avoid competing with the regular action. -/
@[instance_reducible] def action (B : C) [MonObj B] :
    MonoidalLeftAction C (LeftActionModules C B) where
  actionObj X := (translate B X).obj
  actionHomLeft := translateLeft
  actionHomRight X _ _ g := (translate B X).map g
  actionHom {X Y M N} f g := translateLeft f M ≫ (translate B Y).map g
  actionAssocIso := translateAssoc
  actionUnitIso := translateUnit
  actionHom_def _ _ := rfl
  actionHomRight_id X M := (translate B X).map_id _
  id_actionHomLeft X M := Monad.Algebra.Hom.ext (id_whiskerRight X M.A)
  actionHom_comp f f' g g' := by
    apply Monad.Algebra.Hom.ext
    change (f ≫ f') ▷ _ ≫ _ ◁ (g.f ≫ g'.f) =
      (f ▷ _ ≫ _ ◁ g.f) ≫ (f' ▷ _ ≫ _ ◁ g'.f)
    rw [← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_def,
      ← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom]
  actionAssocIso_hom_naturality f g h := by
    apply Monad.Algebra.Hom.ext
    change ((f ⊗ₘ g) ▷ _ ≫ _ ◁ h.f) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ f ▷ _ ≫ _ ◁ (g ▷ _ ≫ _ ◁ h.f)
    rw [← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_def,
      ← MonoidalCategory.tensorHom_def, associator_naturality]
  actionUnitIso_hom_naturality f := by
    apply Monad.Algebra.Hom.ext
    simp [translate_map, translateUnit]
  whiskerLeft_actionHomLeft X _ _ f M := by
    apply Monad.Algebra.Hom.ext
    simp [translateLeft, translateAssoc, translate_map]
  whiskerRight_actionHomLeft X f M := by
    apply Monad.Algebra.Hom.ext
    simp [translateLeft, translateAssoc, translate_obj]
  associator_actionHom X Y Z M := by
    apply Monad.Algebra.Hom.ext
    simp [translateLeft, translateAssoc, translate_obj, translate_map]
  leftUnitor_actionHom X M := by
    apply Monad.Algebra.Hom.ext
    simp [translateLeft, translateAssoc, translate_obj, translateUnit]
  rightUnitor_actionHom X M := by
    apply Monad.Algebra.Hom.ext
    simp [translateLeft, translateAssoc, translateUnit, translate_map]

end LeftActionModules.Braided

end CatLib

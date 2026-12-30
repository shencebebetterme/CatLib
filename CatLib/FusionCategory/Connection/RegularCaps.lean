/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:12:00 +08:00
-/
module

public import CatLib.FusionCategory.Connection.RightAction
public import CatLib.TensorCategory.Module.ActionDualAdjunction

/-! # The caps of left and right regular translations are flat -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem flat_right (B X : C) [ExactPairing X X] :
    FlatCap (RightAction.swap B X) (tensorRightAdjunction X X).counit := by
  intro A
  rw [joinIso_hom,assoc]
  change 𝟙 _ ▷ X ≫ (α_ _ _ _).hom ≫ (B ⊗ A) ◁ ε_ X X ≫ (ρ_ _).hom =
    (α_ B A X).hom ▷ X ≫ (α_ B (A ⊗ X) X).hom ≫
      B ◁ (𝟙 _ ▷ X ≫ (α_ A X X).hom ≫ A ◁ ε_ X X ≫ (ρ_ A).hom)
  rw [id_whiskerRight,id_comp,id_whiskerRight,id_comp,whiskerLeft_comp,
    whiskerLeft_comp,pentagon_assoc,← associator_naturality_right_assoc,rightUnitor_tensor_hom]

theorem flat_left (B X : C) [ExactPairing B B] :
    FlatCap (RightAction.swap B X).symm (actionDualAdjunction C B B).counit := by
  intro A
  rw [joinIso_hom,assoc]
  change (α_ B B (A ⊗ X)).inv ≫ ε_ B B ▷ (A ⊗ X) ≫ (λ_ _).hom =
    B ◁ (α_ B A X).inv ≫ (α_ B (B ⊗ A) X).inv ≫
      ((α_ B B A).inv ≫ ε_ B B ▷ A ≫ (λ_ A).hom) ▷ X
  rw [comp_whiskerRight,comp_whiskerRight,pentagon_inv_assoc,
    ← associator_inv_naturality_left_assoc,leftUnitor_tensor_hom]

end CatLib.Connection

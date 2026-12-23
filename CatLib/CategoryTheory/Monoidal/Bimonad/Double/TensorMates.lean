/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:17:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Paired
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor

/-! # Transposing the naturality square of a crossing -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {A B X Y : C}
set_option maxHeartbeats 800000

theorem left_right {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    (ᘁ(fᘁ)) = f := by
  apply (cancel_mono (ρ_ _).inv).mp
  apply (tensorLeftHomEquiv X Y (Yᘁ) (𝟙_ C)).symm.injective
  erw [tensorLeftHomEquiv_symm_naturality,tensorLeftHomEquiv_symm_naturality,
    show (tensorLeftHomEquiv Y Y (Yᘁ) (𝟙_ C)).symm (ρ_ Y).inv = ε_ Y (Yᘁ) by
      dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_symm_mk]
      monoidal]
  exact (leftAdjointMate_comp_evaluation (fᘁ)).trans (rightAdjointMate_comp_evaluation f)

theorem right_left {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    (ᘁf)ᘁ = f := by
  apply (cancel_mono (λ_ _).inv).mp
  apply (tensorRightHomEquiv X (ᘁY) Y (𝟙_ C)).symm.injective
  erw [tensorRightHomEquiv_symm_naturality,tensorRightHomEquiv_symm_naturality,
    show (tensorRightHomEquiv Y (ᘁY) Y (𝟙_ C)).symm (λ_ Y).inv = ε_ (ᘁY) Y by
      dsimp only [tensorRightHomEquiv,Equiv.coe_fn_symm_mk]
      monoidal]
  exact (rightAdjointMate_comp_evaluation (ᘁf)).trans (leftAdjointMate_comp_evaluation f)

open FusionCenter

theorem tensorPairing_leftMate {A A' B B' : C}
    [HasLeftDual A] [HasLeftDual A'] [HasLeftDual B] [HasLeftDual B']
    (f : A ⟶ A') (g : B ⟶ B') :
    @leftAdjointMate C _ _ (A ⊗ B) (A' ⊗ B') hasLeftDualTensor hasLeftDualTensor
      (f ⊗ₘ g) = (ᘁg) ⊗ₘ (ᘁf) := by
  have h := tensorPairing_rightMate (ᘁg) (ᘁf)
  rw [right_left,right_left] at h
  have e := @left_right C _ _ ((ᘁB') ⊗ (ᘁA')) ((ᘁB) ⊗ (ᘁA))
    hasRightDualTensor hasRightDualTensor ((ᘁg) ⊗ₘ (ᘁf))
  rw [h] at e
  exact e

def turnR {U V X Y : C} [ExactPairing X Y] [HasLeftDual U] [HasLeftDual V]
    (g : X ⊗ (ᘁV) ⟶ (ᘁU) ⊗ X) : Y ⊗ U ⟶ V ⊗ Y :=
  let : HasRightDual X := ⟨Y⟩
  @rightAdjointMate C _ _ _ _ hasRightDualTensor hasRightDualTensor g

def turnL {U V X Y : C} [ExactPairing Y X] [HasRightDual U] [HasRightDual V]
    (g : X ⊗ Vᘁ ⟶ Uᘁ ⊗ X) : Y ⊗ U ⟶ V ⊗ Y :=
  let : HasLeftDual X := ⟨Y⟩
  @leftAdjointMate C _ _ _ _ hasLeftDualTensor hasLeftDualTensor g

attribute [local instance] hasRightDualTensor hasLeftDualTensor

section
variable [ExactPairing X Y] [HasLeftDual A] [HasLeftDual B] {V : C} [HasLeftDual V]

theorem turnR_post (g : X ⊗ (ᘁV) ⟶ (ᘁB) ⊗ X) (f : A ⟶ B) :
    turnR (Y := Y) (g ≫ (ᘁf) ▷ X) = Y ◁ f ≫ turnR g := by
  let : HasRightDual X := ⟨Y⟩
  have e := tensorPairing_rightMate (ᘁf) (𝟙 X)
  rw [right_left,rightAdjointMate_id,tensorHom_id,id_tensorHom] at e
  unfold turnR
  erw [@comp_rightAdjointMate _ _ _ _ _ _ _ (hasRightDualTensor (X := (ᘁB)) (Y := X)) _,e]
  rfl

theorem turnR_pre (g : X ⊗ (ᘁA) ⟶ (ᘁV) ⊗ X) (f : A ⟶ B) :
    turnR (Y := Y) (X ◁ (ᘁf) ≫ g) = turnR g ≫ f ▷ Y := by
  let : HasRightDual X := ⟨Y⟩
  have e := tensorPairing_rightMate (𝟙 X) (ᘁf)
  rw [right_left,rightAdjointMate_id,tensorHom_id,id_tensorHom] at e
  unfold turnR
  erw [@comp_rightAdjointMate _ _ _ _ _ _ _ (hasRightDualTensor (X := X) (Y := (ᘁA))) _,e]
  rfl

end

section
variable [ExactPairing Y X] [HasRightDual A] [HasRightDual B] {V : C} [HasRightDual V]

theorem turnL_post (g : X ⊗ (V)ᘁ ⟶ (B)ᘁ ⊗ X) (f : A ⟶ B) :
    turnL (Y := Y) (g ≫ (fᘁ) ▷ X) = Y ◁ f ≫ turnL g := by
  let : HasLeftDual X := ⟨Y⟩
  have e := tensorPairing_leftMate (fᘁ) (𝟙 X)
  rw [left_right,leftAdjointMate_id,tensorHom_id,id_tensorHom] at e
  unfold turnL
  erw [@comp_leftAdjointMate _ _ _ _ _ _ _ (hasLeftDualTensor (X := (B)ᘁ) (Y := X)) _,e]
  rfl

theorem turnL_pre (g : X ⊗ (A)ᘁ ⟶ (V)ᘁ ⊗ X) (f : A ⟶ B) :
    turnL (Y := Y) (X ◁ (fᘁ) ≫ g) = turnL g ≫ f ▷ Y := by
  let : HasLeftDual X := ⟨Y⟩
  have e := tensorPairing_leftMate (𝟙 X) (fᘁ)
  rw [left_right,leftAdjointMate_id,tensorHom_id,id_tensorHom] at e
  unfold turnL
  erw [@comp_leftAdjointMate _ _ _ _ _ _ _ (hasLeftDualTensor (X := X) (Y := (A)ᘁ)) _,e]
  rfl

end

theorem turnR_input {X' : C} [HasRightDual X] [HasRightDual X']
    [HasLeftDual A] [HasLeftDual B] (g : X ⊗ (ᘁB) ⟶ (ᘁA) ⊗ X)
    (f : X' ⟶ X) :
    turnR (Y := (X)ᘁ) g ≫ B ◁ (f)ᘁ =
      @rightAdjointMate C _ _ _ _ hasRightDualTensor hasRightDualTensor (f ▷ (ᘁB) ≫ g) := by
  have e := tensorPairing_rightMate f (𝟙 (ᘁB))
  rw [rightAdjointMate_id,tensorHom_id,id_tensorHom] at e
  unfold turnR
  erw [comp_rightAdjointMate,e]
  rfl

theorem turnL_input {X' : C} [HasLeftDual X] [HasLeftDual X']
    [HasRightDual A] [HasRightDual B] (g : X ⊗ (B)ᘁ ⟶ (A)ᘁ ⊗ X)
    (f : X' ⟶ X) :
    turnL (Y := (ᘁX)) g ≫ B ◁ (ᘁf) =
      @leftAdjointMate C _ _ _ _ hasLeftDualTensor hasLeftDualTensor (f ▷ (B)ᘁ ≫ g) := by
  have e := tensorPairing_leftMate f (𝟙 (B)ᘁ)
  rw [leftAdjointMate_id,tensorHom_id,id_tensorHom] at e
  unfold turnL
  erw [comp_leftAdjointMate,e]
  rfl

end Centralizer
end CatLib.HopfDouble

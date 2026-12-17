/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:38:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor

/-! # Mates into tensor products with the reversed dual pairing -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem right_of_left {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    (ᘁf)ᘁ = f := by
  apply (cancel_mono (λ_ _).inv).mp
  exact (tensorRightHomEquiv_whiskerLeft_comp_evaluation (ᘁf)).symm.trans
    ((congrArg (tensorRightHomEquiv X (ᘁY) Y (𝟙_ C)) (leftAdjointMate_comp_evaluation f)).trans
      (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := ᘁY) f))

theorem left_of_right {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    (ᘁ(fᘁ)) = f := by
  apply (cancel_mono (ρ_ _).inv).mp
  exact (tensorLeftHomEquiv_whiskerRight_comp_evaluation (fᘁ)).symm.trans
    ((congrArg (tensorLeftHomEquiv X Y (Yᘁ) (𝟙_ C)) (rightAdjointMate_comp_evaluation f)).trans
      (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Yᘁ) f))

theorem tensor_left {A A' B B' : C}
    [HasLeftDual A] [HasLeftDual A'] [HasLeftDual B] [HasLeftDual B']
    (f : A ⟶ A') (g : B ⟶ B') :
    @leftAdjointMate C _ _ (A ⊗ B) (A' ⊗ B') hasLeftDualTensor hasLeftDualTensor
      (f ⊗ₘ g) = (ᘁg) ⊗ₘ (ᘁf) := by
  have t := FusionCenter.tensorPairing_rightMate (ᘁg) (ᘁf)
  rw [right_of_left,right_of_left] at t
  let _ : HasRightDual ((ᘁB') ⊗ (ᘁA')) := hasRightDualTensor
  let _ : HasRightDual ((ᘁB) ⊗ (ᘁA)) := hasRightDualTensor
  have p := left_of_right ((ᘁg) ⊗ₘ (ᘁf))
  rw [t] at p
  exact p

theorem intoTensor_right {A A' B B' : C} [HasRightDual A] [HasRightDual A']
    [HasRightDual B] [HasRightDual B'] [HasRightDual (A ⊗ B)] (f : A ⟶ A') (g : B ⟶ B') :
    @rightAdjointMate C _ _ (A ⊗ B) (A' ⊗ B') _ hasRightDualTensor (f ⊗ₘ g) =
    (gᘁ ⊗ₘ fᘁ) ≫ (rightDualTensorIso A B).inv := by
  rw [← FusionCenter.tensorPairing_rightMate]
  change _ = _ ≫ @rightAdjointMate C _ _ (A ⊗ B) (A ⊗ B) _ hasRightDualTensor (𝟙 _)
  rw [← @comp_rightAdjointMate C _ _ _ _ _ _ hasRightDualTensor,Category.id_comp]

theorem intoTensor_left {A A' B B' : C} [HasLeftDual A] [HasLeftDual A']
    [HasLeftDual B] [HasLeftDual B'] [HasLeftDual (A ⊗ B)] (f : A ⟶ A') (g : B ⟶ B') :
    @leftAdjointMate C _ _ (A ⊗ B) (A' ⊗ B') _ hasLeftDualTensor (f ⊗ₘ g) =
    ((ᘁg) ⊗ₘ (ᘁf)) ≫ (leftDualTensorIso A B).inv := by
  rw [← tensor_left]
  change _ = _ ≫ @leftAdjointMate C _ _ (A ⊗ B) (A ⊗ B) _ hasLeftDualTensor (𝟙 _)
  rw [← @comp_leftAdjointMate C _ _ _ _ _ _ hasLeftDualTensor,Category.id_comp]

end CatLib.Bimonad

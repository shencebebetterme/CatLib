/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:50:56 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.BalancedSquare
public import CatLib.TwoCategory.Modules.Relative.Constraints

/-! # Naturality of the two regular pairings -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
universe u
variable {k : Type u} [Field k] {C D : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D} (F : M ⟶ N)
local notation "R" => MonoidalRightAction.actionRight
local notation "J" => F.obj.toFunctor

theorem naturalityColineator {X Y : C} {m n : M.carrier} (a : X ⟶ Y) (b : m ⟶ n) :
    (J).map (a ⊙ₗₘ b) ≫ δₗ J Y n = δₗ J X m ≫ (a ⊙ₗₘ (J).map b) := by
  rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, (J).map_comp,
    Category.assoc, δₗ_naturality_right, δₗ_naturality_left_assoc]

private theorem interchangeLeft (X : C) (m : M.carrier) (Y : D) :
    μₗ J (mop Y) (X ⊙ₗ m) ≫ (J).map (δₗ (R M.carrier Y) X m) ≫ δₗ J X (m ⊙ᵣ Y) =
      δₗ J X m ⊵ᵣ Y ≫ δₗ (R N.carrier Y) X ((J).obj m) ≫ X ⊴ₗ μₗ J (mop Y) m := by
  apply (cancel_epi (μₗ J X m ⊵ᵣ Y)).mp
  apply (cancel_epi (μₗ (R N.carrier Y) X ((J).obj m))).mp
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, μₗ_comp_δₗ,
    MonoidalRightAction.id_actionHomLeft, Category.id_comp, μₗ_comp_δₗ_assoc]
  erw [reassoc_of% F.obj.interchange, ← (J).map_comp_assoc, μₗ_comp_δₗ, (J).map_id,
    Category.id_comp, μₗ_comp_δₗ, Category.comp_id]

/-- A bimodule functor preserves the regular left pairing by its left lineator. -/
def regularLeftSquare :
    TensorSquare M.regularLeftTensor N.regularLeftTensor (𝟙 (regular k C)) F F where
  app := fun (X : C) m => (μₗIso J X m).symm
  naturality := fun {X Y : C} {_ _} a b => naturalityColineator F (X := X) (Y := Y) a b
  left := fun A (X : C) m => by
    change μₗ J A (X ⊙ₗ m) ≫ (J).map (αₗ A X m).inv ≫ δₗ J (A ⊗ X) m =
      A ⊴ₗ δₗ J X m ≫ (αₗ A X ((J).obj m)).inv ≫
        (𝟙 (A ⊗ X) ⊙ₗₘ 𝟙 ((J).obj m))
    rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id, Category.comp_id,
      ← δₗ_associativity_inv, μₗ_comp_δₗ_assoc]
  right := fun Y (X : C) m => by
    change _ = _ ≫ _ ≫ (𝟙 X ⊙ₗₘ μₗ J (mop Y) m)
    rw [MonoidalLeftAction.id_actionHom]
    exact interchangeLeft F X m Y

theorem regularLeftSquare_balanced : (regularLeftSquare F).Balanced := by
  intro (X : C) Y m
  change (J).map (αₗ X Y m).hom ≫ δₗ J X (Y ⊙ₗ m) = δₗ J (X ⊗ Y) m ≫
    (𝟙 (X ⊗ Y) ⊙ₗₘ 𝟙 ((J).obj m)) ≫ (αₗ X Y ((J).obj m)).hom ≫
      (𝟙 X ⊙ₗₘ μₗ J Y m)
  rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
    MonoidalLeftAction.id_actionHom, δₗ_associativity_assoc, ← MonoidalLeftAction.actionHomRight_comp,
    δₗ_comp_μₗ, MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- A bimodule functor preserves the regular right pairing by its right lineator. -/
def regularRightSquare :
    TensorSquare M.regularRightTensor N.regularRightTensor F (𝟙 (regular k D)) F where
  app := fun m (Y : D) => (μₗIso J (mop Y) m).symm
  naturality := fun {m n} {X Y : D} a (b : X ⟶ Y) => by
    change (J).map (a ⊙ᵣₘ b) ≫ δₗ J (mop Y) n =
      δₗ J (mop X) m ≫ ((J).map a ⊙ᵣₘ b)
    change (J).map (b.mop ⊙ₗₘ a) ≫ δₗ J (mop Y) n =
      δₗ J (mop X) m ≫ (b.mop ⊙ₗₘ (J).map a)
    rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, (J).map_comp,
      Category.assoc, δₗ_naturality_right, δₗ_naturality_left_assoc]
  left := fun A m (Y : D) => by
    change _ = _ ≫ _ ≫ (μₗ J A m ⊙ᵣₘ 𝟙 Y)
    rw [MonoidalRightAction.actionHom_id]
    exact F.obj.interchange_oplax A m Y
  right := fun Y m (X : D) => by
    change μₗ J (mop Y) (m ⊙ᵣ X) ≫ (J).map (αᵣ m X Y).inv ≫ δₗ J (mop (X ⊗ Y)) m =
      δₗ J (mop X) m ⊵ᵣ Y ≫ (αᵣ ((J).obj m) X Y).inv ≫
        (𝟙 ((J).obj m) ⊙ᵣₘ 𝟙 (X ⊗ Y))
    rw [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    erw [← δₗ_associativity_inv J (mop Y) (mop X), μₗ_comp_δₗ_assoc]
    rfl

theorem regularRightSquare_balanced : (regularRightSquare F).Balanced := by
  intro m X (Y : D)
  change (J).map (αᵣ m X Y).inv ≫ δₗ J (mop (X ⊗ Y)) m =
    δₗ J (mop Y) (m ⊙ᵣ X) ≫ (δₗ J (mop X) m ⊙ᵣₘ 𝟙 Y) ≫
      (αᵣ ((J).obj m) X Y).inv ≫ (𝟙 ((J).obj m) ⊙ᵣₘ 𝟙 (X ⊗ Y))
  rw [MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  exact (δₗ_associativity_inv J (mop Y) (mop X) m).symm

end CatLib.FiniteSemisimpleBimoduleCategory

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:58:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.LinkSliding

/-! # Evaluating the two ends of a link -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C


def mate {Y D : C} (e : Y ⊗ D ⟶ 𝟙_ C) : Y ⊗ D ⟶ A :=
  p Y ▷ D ≫ (α_ _ _ _).hom ≫ A ◁ e ≫ (ρ_ A).hom

theorem mate_act {Y D : C} (e : Y ⊗ D ⟶ 𝟙_ C) (X : C) :
    mate k C e ▷ X ≫ a X =
      (α_ Y D X).hom ≫ Y ◁ (doubleBraiding D X).hom ≫ (α_ _ _ _).inv ≫
        e ▷ X ≫ (λ_ X).hom := by
  have h : e ▷ X ≫ (λ_ X).hom =
      (β_ (Y ⊗ D) X).hom ≫ X ◁ e ≫ (ρ_ X).hom := by
    rw [← braiding_naturality_left_assoc,braiding_rightUnitor]
  have j : Y ◁ (β_ X D).hom ≫ (α_ Y D X).inv ≫ e ▷ X ≫ (λ_ X).hom =
      (α_ Y X D).inv ≫ (β_ X Y).inv ▷ D ≫ (α_ X Y D).hom ≫ X ◁ e ≫ (ρ_ X).hom := by
    have g := braiding_naturality_right X e
    rw [braiding_tensor_right_hom,braiding_tensorUnit_right] at g
    apply (cancel_epi ((α_ X Y D).inv ≫ (β_ X Y).hom ▷ D ≫ (α_ Y X D).hom)).mp
    simp only [assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,Iso.hom_inv_id,
      id_whiskerRight,id_comp,Iso.inv_hom_id_assoc]
    rw [← reassoc_of% g]
    simp
  calc
    _ = (α_ Y D X).hom ≫ p Y ▷ (D ⊗ X) ≫ (α_ _ _ _).hom ≫
        A ◁ (α_ Y D X).inv ≫ A ◁ (e ▷ X ≫ (λ_ X).hom) ≫ a X := by
      simp only [mate,comp_whiskerRight,assoc,whiskerLeft_comp]
      monoidal
    _ = (α_ Y D X).hom ≫ Y ◁ (β_ D X).hom ≫ (α_ _ _ _).inv ≫
        test (p Y) (a X) ▷ D ≫ (α_ _ _ _).hom ≫ X ◁ e ≫ (ρ_ X).hom := by
      rw [h,braiding_tensor_left_hom]
      calc
        _ = (α_ Y D X).hom ≫ p Y ▷ (D ⊗ X) ≫ (A ⊗ Y) ◁ (β_ D X).hom ≫
            (α_ _ _ _).hom ≫ A ◁ ((α_ _ _ _).inv ≫ (β_ Y X).hom ▷ D ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv ≫ (A ⊗ X) ◁ e ≫ a X ▷ (𝟙_ C) ≫ (ρ_ X).hom := by
          rw [rightUnitor_naturality]
          monoidal
        _ = _ := by
          rw [← whisker_exchange_assoc,whisker_exchange_assoc (a X) e]
          unfold test
          monoidal
    _ = _ := by
      rw [test_insert]
      simp only [doubleBraiding,Iso.trans_hom,whiskerLeft_comp,assoc,j]

end CatLib.AdjointEnd

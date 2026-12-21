/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:23:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.FourierUnit

/-! # The braided coproduct on the adjoint end

Transpose the half-braiding at X and move the remaining A strand through
X*. After projection to Y this is dual to the coend multiplication
in Shimizu, *Non-degeneracy conditions*, (3.2).
-/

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


def splitAt (X : C) : A ⟶ (X ⊗ (Xᘁ)) ⊗ A :=
  tensorRightHomEquiv A X (Xᘁ) _ (b X).hom ≫ (α_ _ _ _).hom ≫
    X ◁ (β_ A (Xᘁ)).hom ≫ (α_ _ _ _).inv

theorem splitAt_dinat {X Y : C} (f : X ⟶ Y) :
    splitAt k C X ≫ f ▷ (Xᘁ) ▷ A = splitAt k C Y ≫ (Y ◁ (fᘁ)) ▷ A := by
  have h : A ◁ f ≫ (b Y).hom = (b X).hom ≫ f ▷ A := (Z).2.naturality f
  have e := transpose f (b Y).hom
  rw [h,tensorRightHomEquiv_naturality] at e
  unfold splitAt
  simp only [assoc]
  rw [← associator_inv_naturality_left,whisker_exchange_assoc,
    ← associator_naturality_left_assoc,← assoc,e,
    ← associator_inv_naturality_middle,← whiskerLeft_comp_assoc,
    ← braiding_naturality_right,assoc,associator_naturality_right_assoc,whiskerLeft_comp,assoc]

def coproduct : A ⟶ A ⊗ A :=
  ((regular k C).right (splitAt k C) (splitAt_dinat k C)).choose

local notation "Δ" => coproduct k C

theorem coproduct_proj (X : C) :
    Δ ≫ π X ▷ A = splitAt k C X :=
  ((regular k C).right (splitAt k C) (splitAt_dinat k C)).choose_spec X

theorem coproduct_test (X : C) : test Δ (a X) = (b X).hom := by
  apply (tensorRightHomEquiv A X (Xᘁ) _).injective
  apply (cancel_mono ((α_ X A (Xᘁ)).hom ≫ X ◁ (β_ A (Xᘁ)).hom ≫
    (α_ X (Xᘁ) A).inv)).mp
  rw [test_spec,← proj_act,coproduct_proj]
  rfl

theorem coproduct_act (X Y : C) :
    a (X ⊗ Y) = (α_ _ _ _).inv ≫ test Δ (a X) ▷ Y ≫
      (α_ _ _ _).hom ≫ X ◁ a Y := by rw [coproduct_test,act_tensor]


theorem test_map {W Y V X : C} (f : W ⟶ A ⊗ Y) (j : Y ⟶ V) :
    test (f ≫ A ◁ j) (a X) = test f (a X) ≫ X ◁ j := by
  simp only [test,comp_whiskerRight,assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc]
  rw [braiding_naturality_left,whiskerLeft_comp,assoc,
    associator_inv_naturality_right_assoc,whisker_exchange]

theorem test_coproduct {W Y X : C} (f : W ⟶ A ⊗ Y) :
    test (f ≫ Δ ▷ Y ≫ (α_ _ _ _).hom) (a X) =
    f ▷ X ≫ (α_ _ _ _).hom ≫ A ◁ (β_ Y X).hom ≫ (α_ _ _ _).inv ≫
      (b X).hom ▷ Y ≫ (α_ _ _ _).hom := by
  rw [← coproduct_test]
  unfold test
  rw [braiding_tensor_left_hom]
  calc
    _ = f ▷ X ≫ (α_ _ _ _).hom ≫ Δ ▷ (Y ⊗ X) ≫
        (A ⊗ A) ◁ (β_ Y X).hom ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ A ◁ (β_ A X).hom ≫ (α_ _ _ _).inv ≫ a X ▷ A) ▷ Y ≫
          (α_ _ _ _).hom := by monoidal
    _ = _ := by
      rw [← whisker_exchange_assoc]
      monoidal

theorem insert_coproduct (Y : C) :
    p Y ≫ Δ ▷ Y ≫ (α_ _ _ _).hom = p Y ≫ A ◁ p Y := by
  apply test_ext k C
  intro X
  rw [test_coproduct,test_map,test_insert,insert_slide]

end CatLib.AdjointEnd

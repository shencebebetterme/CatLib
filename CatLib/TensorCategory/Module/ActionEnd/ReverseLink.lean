/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:13:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.TurnSquare

/-! # The turn reverses the monodromy copairing -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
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

local notation "R" => reverseBraiding C
local notation "qr" => @Q k _ C _ _ R
local notation "pr" => @insert k _ C _ _ R
local notation "tr" => @test C _ _ R


omit [BraidedCategory C] in
theorem cap_tensor_ext {D Y W : C} {f g : W ⟶ D ⊗ Y} (h :
    (Dᘁ) ◁ f ≫ (α_ _ _ _).inv ≫ ε_ D (Dᘁ) ▷ Y =
    (Dᘁ) ◁ g ≫ (α_ _ _ _).inv ≫ ε_ D (Dᘁ) ▷ Y) : f = g := by
  apply (tensorLeftHomEquiv W D (Dᘁ) Y).symm.injective
  simp only [tensorLeftHomEquiv,Equiv.coe_fn_symm_mk]
  rw [← assoc _ (_ ▷ _),← assoc, h]
  simp only [assoc]

theorem reverse_insert_aux (D Y : C) :
    D ◁ p Y ≫ (α_ _ _ _).inv ≫ (β_ A D).inv ▷ Y =
    (β_ Y D).inv ≫ p Y ▷ D ≫ (α_ _ _ _).hom ≫ A ◁ (β_ Y D).hom ≫ (α_ _ _ _).inv := by
  have e := braiding_inv_naturality_right D (p Y)
  rw [braiding_tensor_left_inv] at e
  rw [← assoc (β_ Y D).inv,← e]
  simp

theorem test_bend (D Y : C) : tr (p Y) (bend k C D) = (β_ Y D).hom := by
  apply cap_tensor_ext k C
  let E := Dᘁ
  let e := ε_ D (Dᘁ)
  change E ◁ (p Y ▷ D ≫ (α_ _ _ _).hom ≫ A ◁ (β_ D Y).inv ≫ (α_ _ _ _).inv ≫
    bend k C D ▷ Y) ≫ (α_ _ _ _).inv ≫ e ▷ Y = _
  calc
    _ = (α_ E Y D).inv ≫ (E ◁ p Y ≫ (α_ _ _ _).inv) ▷ D ≫
        (α_ _ _ _).hom ≫ (E ⊗ A) ◁ (β_ D Y).inv ≫ (α_ _ _ _).inv ≫
        (α_ _ _ _).hom ▷ Y ≫ (E ◁ bend k C D ≫ e) ▷ Y := by monoidal
    _ = (α_ E Y D).inv ≫ (E ◁ p Y ≫ (α_ _ _ _).inv ≫ (β_ A E).inv ▷ Y) ▷ D ≫
        (α_ _ _ _).hom ≫ (A ⊗ E) ◁ (β_ D Y).inv ≫ (α_ _ _ _).inv ≫
        (a E ▷ D ≫ e) ▷ Y := by
      rw [show E ◁ bend k C D ≫ e = _ from bend_eval k C D]
      simp only [comp_whiskerRight,assoc]
      erw [← comp_whiskerRight_assoc (α_ E A D).hom,Iso.hom_inv_id,id_whiskerRight,id_comp]
      rw [associator_naturality_left_assoc ((β_ A E).inv),← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc]
    _ = (α_ E Y D).inv ≫ (β_ Y E).inv ▷ D ≫ test (p Y) (a E) ▷ D ≫
        (α_ _ _ _).hom ≫ E ◁ (β_ D Y).inv ≫ (α_ _ _ _).inv ≫ e ▷ Y := by
      rw [reverse_insert_aux]
      simp only [test,comp_whiskerRight,assoc]
      rw [associator_naturality_left_assoc (a E),← whisker_exchange_assoc (a E),
        associator_inv_naturality_left_assoc (a E)]
    _ = _ := by
      rw [test_insert]
      have h := braiding_inv_naturality_left e Y
      rw [braiding_tensor_right_inv,braiding_inv_tensorUnit_right] at h
      have j := braiding_inv_naturality_right Y e
      rw [braiding_tensor_left_inv,braiding_inv_tensorUnit_left] at j
      apply (cancel_epi ((α_ E D Y).hom ≫ E ◁ (β_ Y D).inv)).mp
      dsimp only [E,e] at *
      simp only [assoc] at h j ⊢
      rw [← whiskerLeft_comp_assoc _ (β_ Y D).inv,Iso.inv_hom_id,whiskerLeft_id,id_comp,
        Iso.hom_inv_id_assoc]
      have j' := congrArg ((α_ Y (Dᘁ) D).hom ≫ ·) j
      simp only [Iso.hom_inv_id_assoc] at j'
      rw [← j']
      rw [← reassoc_of% h]
      simp

theorem turn_insert (Y : C) : p Y ≫ turn k C ▷ Y = pr Y := by
  apply @test_ext k _ C _ _ R
  intro D
  rw [@test_insert k _ C _ _ R]
  change _ = (β_ Y D).hom
  rw [← test_bend k C D Y,← turn_act]
  simp only [test,comp_whiskerRight,assoc,associator_naturality_left_assoc,
    ← whisker_exchange_assoc (turn k C),associator_inv_naturality_left_assoc]

theorem turn_Q : Q k C ≫ turn k C ▷ A = qr := by
  apply read_ext k C
  intro X
  rw [read_left]
  exact turn_insert k C X

end CatLib.AdjointEnd

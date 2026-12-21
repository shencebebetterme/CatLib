/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:03:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.GaussSum

/-! # Multiplication by the twist and invariance of the Frobenius pairing -/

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

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "u" => twistElement k C r
local notation "θ" => r.θ.hom.app

local notation "m" => multiply k C

omit [BraidedCategory C] in
@[reassoc]
theorem mul_act (X : C) : m ▷ X ≫ a X = (α_ _ _ _).hom ≫ A ◁ a X ≫ a X := by
  have g := (operations k C C).mul X
  change (𝟙 _ ≫ (μ[Z]).f) ▷ X ≫ a X = (α_ A A X).hom ≫ A ◁ a X ≫ a X at g
  rw [id_comp,Reynolds.lift_mul] at g
  exact g

@[reassoc]
theorem twist_mul : u ▷ A ≫ m = (λ_ A).hom ≫ t := by
  apply act_ext k C
  intro X
  rw [comp_whiskerRight,assoc,mul_act,comp_whiskerRight,assoc,twist_act,
    associator_naturality_left_assoc,← whisker_exchange_assoc,twistElement_act]
  monoidal

@[reassoc]
theorem twist_after_mul : m ≫ t = t ▷ A ≫ m := by
  apply act_ext k C
  intro X
  simp only [comp_whiskerRight,assoc,twist_act,mul_act_assoc,mul_act,
    associator_naturality_left_assoc,← whisker_exchange_assoc t]

@[reassoc]
theorem mul_twist : A ◁ t ≫ m = m ≫ t := by
  apply act_ext k C
  intro X
  rw [comp_whiskerRight,assoc,mul_act,comp_whiskerRight,assoc,twist_act,
    ← assoc (m ▷ X),mul_act,associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,twist_act,
    whiskerLeft_comp,assoc,act_nat,assoc,assoc]

omit [BraidedCategory C] in
@[reassoc]
theorem slide_mul (X : C) :
    (α_ A A X).hom ≫ A ◁ (b X).hom ≫ (α_ _ _ _).inv ≫
      (b X).hom ▷ A ≫ (α_ _ _ _).hom ≫ X ◁ m = m ▷ X ≫ (b X).hom := by
  have eq := (μ[Z]).comm X
  rw [Reynolds.lift_mul] at eq
  simp only [Center.tensor_β,Iso.trans_hom,assoc] at eq
  exact eq.symm

omit [BraidedCategory C] in
theorem slide_form {l : A ⟶ 𝟙_ C} (h : Invariant k C l) (X : C) :
    (b X).hom ▷ A ≫ (α_ _ _ _).hom ≫ X ◁ (m ≫ l) ≫ (ρ_ X).hom =
      (α_ _ _ _).hom ≫ A ◁ (b X).inv ≫ (α_ _ _ _).inv ≫ (m ≫ l) ▷ X ≫ (λ_ X).hom := by
  apply (cancel_epi ((α_ A A X).hom ≫ A ◁ (b X).hom ≫ (α_ _ _ _).inv)).mp
  simp only [assoc,Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc A (b X).hom,Iso.hom_inv_id,whiskerLeft_id,id_comp,
    Iso.hom_inv_id_assoc]
  simp only [whiskerLeft_comp,assoc,slide_mul_assoc,comp_whiskerRight]
  rw [← assoc (b X).hom,show (b X).hom ≫ X ◁ l = _ from h X,assoc,assoc,Iso.inv_hom_id,comp_id]

theorem spun_form {l : A ⟶ 𝟙_ C} (h : Invariant k C l) (X : C) :
    spun k C r X ▷ A ≫ (α_ X A A).hom ≫ X ◁ (m ≫ l) ≫ (ρ_ X).hom =
    (b X).inv ≫ (t ≫ l) ▷ X ≫ (λ_ X).hom := by
  simp only [spun,comp_whiskerRight,assoc,slide_form k C h]
  rw [associator_naturality_left_assoc,← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,
    twist_mul,comp_whiskerRight]
  monoidal

theorem fourier_act (l : A ⟶ 𝟙_ C) (X : C) :
    fourier k C l ▷ X ≫ a X = A ◁ p X ≫ (α_ _ _ _).inv ≫ (m ≫ l) ▷ X ≫ (λ_ X).hom := by
  calc
    _ = ((ρ_ A).inv ≫ A ◁ Q k C ≫ (α_ _ _ _).inv) ▷ X ≫
        (α_ _ _ _).hom ≫ (m ≫ l) ▷ (A ⊗ X) ≫ (𝟙_ C) ◁ a X ≫ (λ_ X).hom := by
      rw [leftUnitor_naturality]
      unfold fourier
      monoidal
    _ = _ := by
      rw [← whisker_exchange_assoc]
      unfold insert
      monoidal

end CatLib.AdjointEnd

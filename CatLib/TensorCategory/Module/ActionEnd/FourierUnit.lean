/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:18:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ReverseFourier

/-! # The normalization constant for the Fourier transform -/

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

def unit : 𝟙_ C ⟶ A := η[(underlying k C C).X]

def augment : A ⟶ 𝟙_ C := (ρ_ A).inv ≫ a (𝟙_ C)

local notation "i" => unit k C
local notation "j" => augment k C

omit [BraidedCategory C] in
theorem unit_act (X : C) : i ▷ X ≫ a X = (λ_ X).hom :=
  (operations k C C).one X

omit [BraidedCategory C] in
theorem unit_aug : i ≫ j = 𝟙 _ := by
  rw [augment,rightUnitor_inv_naturality_assoc,unit_act]
  monoidal

omit [BraidedCategory C] in
theorem unit_mul : i ▷ A ≫ m = (λ_ A).hom := by
  apply act_ext k C
  intro X
  rw [comp_whiskerRight,assoc,mul_act,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,unit_act]
  monoidal

omit [BraidedCategory C] in
theorem mul_unit : A ◁ i ≫ m = (ρ_ A).hom := by
  apply act_ext k C
  intro X
  rw [comp_whiskerRight,assoc,mul_act,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,unit_act]
  monoidal

omit [BraidedCategory C] in
theorem proj_unit (X : C) : i ≫ π X = η_ X (Xᘁ) := by
  rw [component,← act_eval,unit_act]
  simp only [tensorRightHomEquiv,Equiv.coe_fn_mk]
  monoidal

theorem insert_unit : p (𝟙_ C) = i ≫ (ρ_ A).inv := by
  apply test_ext k C
  intro X
  rw [test_insert]
  simp only [test,braiding_inv_tensorUnit_right,braiding_tensorUnit_left]
  calc
    _ = (λ_ X).hom ≫ (λ_ X).inv ≫ i ▷ X ≫ a X ≫ (ρ_ X).inv := by
      rw [← assoc (i ▷ X),unit_act,Iso.inv_hom_id_assoc]
    _ = _ := by monoidal

theorem fourier_aug (l : A ⟶ 𝟙_ C) : fourier k C l ≫ j = l := by
  rw [augment,rightUnitor_inv_naturality_assoc,fourier_act,insert_unit]
  calc
    _ = (ρ_ A).inv ≫ A ◁ i ≫ m ≫ l := by monoidal
    _ = _ := by rw [← assoc (A ◁ i),mul_unit,Iso.inv_hom_id_assoc]

theorem unit_fourier (l : A ⟶ 𝟙_ C) :
    i ≫ fourier k C l = Q k C ≫ l ▷ A ≫ (λ_ A).hom := by
  rw [fourier,rightUnitor_inv_naturality_assoc,← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,unit_mul]
  monoidal

end CatLib.AdjointEnd

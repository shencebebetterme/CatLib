/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:10:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Oplax
public import CatLib.TensorCategory.Module.LeftActionMonad
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The bimonad given by left tensoring with a lax central bialgebra -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace LaxCentralBialgebra
variable [MonObj H] [ComonObj H] (r : LaxCentralBialgebra H)

theorem unit_tensor (X Y : C) :
    ((λ_ (X ⊗ Y)).inv ≫ η[H] ▷ (X ⊗ Y)) ≫ r.split X Y =
      ((λ_ X).inv ≫ η[H] ▷ X) ⊗ₘ ((λ_ Y).inv ≫ η[H] ▷ Y) := by
  have h : η[H] ▷ X ≫ r.s X = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ η[H] := by rw [assoc,r.one]
  rw [LaxCentralCoalgebra.split,assoc,← comp_whiskerRight_assoc,r.one_comul,comp_whiskerRight,
    assoc,cross_left Y η[H] η[H] h,← tensorHom_comp_tensorHom]
  unfold cross
  monoidal

theorem product_tensor (X Y : C) :
    ((α_ H H (X ⊗ Y)).inv ≫ μ[H] ▷ (X ⊗ Y)) ≫ r.split X Y =
      H ◁ r.split X Y ≫ r.split (H ⊗ X) (H ⊗ Y) ≫
        (((α_ H H X).inv ≫ μ[H] ▷ X) ⊗ₘ ((α_ H H Y).inv ≫ μ[H] ▷ Y)) := by
  have h : μ[H] ▷ X ≫ r.s X = doubleCross (r.s X) ≫ X ◁ μ[H] := by
    simp only [doubleCross,assoc,r.mul]
  unfold LaxCentralCoalgebra.split
  rw [assoc,← comp_whiskerRight_assoc,r.mul_comul,comp_whiskerRight,comp_whiskerRight,
    assoc,assoc,cross_left Y μ[H] μ[H] h,whiskerLeft_comp,assoc,assoc,
    whisker_exchange_assoc,← tensorHom_comp_tensorHom,r.columns_assoc]
  rw [MonoidalCategory.tensorHom_def' Δ[H]]
  monoidal

include r in
theorem product_unit :
    ((α_ H H (𝟙_ C)).inv ≫ μ[H] ▷ (𝟙_ C)) ≫ ε[H] ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom =
      H ◁ (ε[H] ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ≫ ε[H] ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
  rw [assoc,← comp_whiskerRight_assoc,r.mul_counit,MonoidalCategory.tensorHom_def']
  monoidal

@[instance_reducible] def bimonad : IsBimonad (leftActionMonad C H) where
  toOplaxMonoidal := r.oplax
  unit_tensor := r.unit_tensor
  mul_tensor := r.product_tensor
  mul_one := r.product_unit
  unit_one := by
    change ((λ_ (𝟙_ C)).inv ≫ η[H] ▷ (𝟙_ C)) ≫ ε[H] ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = _
    rw [assoc,← comp_whiskerRight_assoc,r.one_counit,id_whiskerRight,id_comp,Iso.inv_hom_id]
    rfl

end LaxCentralBialgebra
end CatLib.Bimonad

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:25:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BimoduleInvariants
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Central points of a bimodule

The two extensions of a point along the regular actions agree exactly
when they give a bimodule map from the regular bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    (M : Bimod (Mon.mk B) (Mon.mk B))
local notation "P" => Bimod.regular (Mon.mk B)
variable (z : 𝟙_ C ⟶ M.X)

def fromLeft : B ⟶ M.X := (ρ_ B).inv ≫ B ◁ z ≫ M.actLeft
def fromRight : B ⟶ M.X := (λ_ B).inv ≫ z ▷ B ≫ M.actRight

theorem fromLeft_linear :
    μ[B] ≫ fromLeft B M z = B ◁ fromLeft B M z ≫ M.actLeft := by
  have h : μ[B] ▷ M.X ≫ M.actLeft =
      (α_ B B M.X).hom ≫ B ◁ M.actLeft ≫ M.actLeft := M.left_assoc
  rw [fromLeft, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h]
  monoidal

theorem fromRight_linear :
    μ[B] ≫ fromRight B M z = fromRight B M z ▷ B ≫ M.actRight := by
  rw [fromRight, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, M.right_assoc]
  monoidal

def ofCentral (h : fromLeft B M z = fromRight B M z) : P ⟶ M where
  hom := fromLeft B M z
  left_act_hom := fromLeft_linear B M z
  right_act_hom := by
    rw [h]
    exact fromRight_linear B M z

theorem ofCentral_mul (h : fromLeft B M z = fromRight B M z)
    (m : M ⟶ P) (a : 𝟙_ C ⟶ B) (hm : z ≫ m.hom = a) :
    (ofCentral B M z h ≫ m).hom = Invariant.right B P a := by
  change ((ρ_ B).inv ≫ B ◁ z ≫ M.actLeft) ≫ m.hom = (ρ_ B).inv ≫ B ◁ a ≫ (P).actLeft
  rw [Category.assoc, Category.assoc, m.left_act_hom, ← whiskerLeft_comp_assoc, hm]

variable [BraidedCategory C] [IsCommMonObj B]

omit [BraidedCategory C] [IsCommMonObj B] in
theorem fromLeft_scalar (a : 𝟙_ C ⟶ B) :
    Invariant.left B P a ≫ fromLeft B M z = fromLeft B M z ≫ Invariant.left B M a := by
  change ((λ_ B).inv ≫ a ▷ B ≫ μ[B]) ≫ _ = _
  rw [Category.assoc, Category.assoc, fromLeft_linear, Invariant.comp_left,
    MonoidalCategory.tensorHom_def, Category.assoc]

omit [BraidedCategory C] [IsCommMonObj B] in
theorem fromRight_scalar (a : 𝟙_ C ⟶ B) :
    Invariant.right B P a ≫ fromRight B M z = fromRight B M z ≫ Invariant.right B M a := by
  change ((ρ_ B).inv ≫ B ◁ a ≫ μ[B]) ≫ _ = _
  rw [Category.assoc, Category.assoc, fromRight_linear, Invariant.comp_right,
    MonoidalCategory.tensorHom_def', Category.assoc]

theorem fromLeft_scale (a : 𝟙_ C ⟶ B) :
    fromLeft B M (z ≫ Invariant.left B M a) = fromLeft B M z ≫ Invariant.left B M a := by
  rw [fromLeft, fromLeft, whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc, Invariant.left_linear]

omit [BraidedCategory C] [IsCommMonObj B] in
theorem fromRight_scale (a : 𝟙_ C ⟶ B) :
    fromRight B M (z ≫ Invariant.left B M a) = fromRight B M z ≫ Invariant.left B M a := by
  rw [fromRight, fromRight, comp_whiskerRight, Category.assoc, Category.assoc,
    Category.assoc, Invariant.left_actRight]

end CatLib.Frobenius.Hochschild

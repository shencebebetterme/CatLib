/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:48:01 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.SourceAction
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # The action of an endomorphism of the target identity

Inserting a coupon on the identity strand at the target of a 1-cell
gives a natural endomorphism of the hom category. At a common boundary
this agrees with the source action on the next strand.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {X Y Z : B} {f g : X ⟶ Y}

/-- Insert `z : 𝟙 Y ⟶ 𝟙 Y` at the target of `f : X ⟶ Y` using the right unitor. -/
def targetAction (f : X ⟶ Y) (z : 𝟙 Y ⟶ 𝟙 Y) : f ⟶ f :=
  (ρ_ f).inv ≫ f ◁ z ≫ (ρ_ f).hom

@[reassoc]
theorem targetAction_naturality (z : 𝟙 Y ⟶ 𝟙 Y) (u : f ⟶ g) :
    targetAction f z ≫ u = u ≫ targetAction g z := by
  simp only [targetAction, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

@[simp] theorem targetAction_id (f : X ⟶ Y) : targetAction f (𝟙 (𝟙 Y)) = 𝟙 f := by
  simp [targetAction]

theorem targetAction_smul {k : Type*} [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]
    (r : k) (f : X ⟶ Y) (z : 𝟙 Y ⟶ 𝟙 Y) :
    targetAction f (r • z) = r • targetAction f z := by
  rw [targetAction, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rfl

@[simp] theorem targetAction_unit (z : 𝟙 Y ⟶ 𝟙 Y) : targetAction (𝟙 Y) z = z := by
  unfold targetAction
  bicategory

theorem targetAction_comp (f : X ⟶ Y) (g : Y ⟶ Z) (z : 𝟙 Z ⟶ 𝟙 Z) :
    targetAction (f ≫ g) z = f ◁ targetAction g z := by
  unfold targetAction
  bicategory

/-- A coupon on `𝟙 Y` can be inserted on either side of the common boundary. -/
theorem targetAction_whiskerRight (f : X ⟶ Y) (z : 𝟙 Y ⟶ 𝟙 Y) (g : Y ⟶ Z) :
    targetAction f z ▷ g = f ◁ sourceAction z g := by
  unfold targetAction sourceAction
  bicategory

end CatLib.TwoCategory.StateSum

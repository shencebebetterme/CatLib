/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:32:00 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Coherence
public import CatLib.TensorCategory.Center.Bimodule.Product
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The tensor of two sets of generators
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable {X Y : C} {M N : Modules A} (i : X ⟶ M.X) (j : Y ⟶ N.X) (R : Modules A)

theorem pair_front : pair i j = X ◁ j ≫ front M i N := by
  rw [pair, tensorHom_def', assoc, front]

theorem pair_back : pair i j = i ▷ Y ≫ back N j M := by
  rw [pair, MonoidalCategory.tensorHom_def, assoc, back]

@[reassoc] theorem rightLift_pair :
    rightLift (M ⊗ N) (pair i j) =
      (α_ X Y A).hom ≫ X ◁ rightLift N j ≫ front M i N := by
  rw [pair_front, rightLift, comp_whiskerRight, assoc, front_right,
    associator_naturality_middle_assoc, rightLift, whiskerLeft_comp, assoc]

@[reassoc] theorem pair_middle :
    X ◁ back N j R ≫ front M i (R ⊗ N) ≫ (α_ M R N).inv.hom =
      (α_ X R.X Y).inv ≫ front M i R ▷ Y ≫ back N j (M ⊗ R) := by
  have e := front_middle R i j
  rw [← Iso.inv_comp_eq] at e
  have u : (α_ M R N).hom.hom ≫ (α_ M R N).inv.hom = 𝟙 _ :=
    congrArg Bimod.Hom.hom (α_ M R N).hom_inv_id
  rw [back, ← assoc, ← e, back]
  simp only [assoc, u, comp_id]

@[reassoc] theorem back_pair :
    back M i R ▷ Y ≫ back N j (R ⊗ M) ≫ (α_ R M N).hom.hom =
      (α_ R.X X Y).hom ≫ back (M ⊗ N) (pair i j) R := by
  rw [back, comp_whiskerRight, assoc, back_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, pair_back]
  rfl

end CatLib.BimoduleCenter

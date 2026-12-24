/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:13:13 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Product
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Multiplicativity on the free generators

Outside copies of the algebra are absorbed by the module actions. A single
copy of the algebra unit remains between the two generators.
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

variable (P : Center (Modules A)) {X Y : C} {M N : Modules A}
variable (f : X ⟶ M.X) (g : Y ⟶ N.X)

theorem swap_elements :
    (P.1.X ◁ f ≫ q P.1 M ≫ swap P M) ▷ Y ≫
      (M ⊗ P.1).X ◁ g ≫ q (M ⊗ P.1) N ≫ (α_ M P.1 N).hom.hom ≫
      (M ◁ (P.2.β N).hom).hom =
    (α_ P.1.X X Y).hom ≫ P.1.X ◁ pair f g ≫ q P.1 (M ⊗ N) ≫ swap P (M ⊗ N) ≫
      (α_ M N P.1).hom.hom := by
  rw [comp_whiskerRight, assoc, comp_whiskerRight, assoc, ← whisker_exchange_assoc,
    ← q_first_assoc, ← swap_pair, ← whisker_exchange_assoc, q_assoc_assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc,
    pair, MonoidalCategory.tensorHom_def, whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]

set_option quotPrecheck false
local notation "eval₂" => A ◁ X ◁ evaluate P.1 g ≫ evaluate (N ⊗ P.1) f

theorem test_first :
    test P X ▷ Y ≫ (α_ A (X ⊗ P.1.X) Y).hom ≫ A ◁ (α_ X P.1.X Y).hom ≫
      A ◁ X ◁ test P Y ≫ (eval₂) =
    (α_ P.1.X X Y).hom ≫ P.1.X ◁ pair f g ≫ q P.1 (M ⊗ N) ≫ swap P (M ⊗ N) ≫
      (α_ M N P.1).hom.hom := by
  erw [← whiskerLeft_comp_assoc A (X ◁ test P Y), ← whiskerLeft_comp, test_eval P g,
    ← assoc (P.1.X ◁ g), whiskerLeft_comp, whiskerLeft_comp, assoc (A ◁ X ◁ _),
    ← evaluate_second (P.1 ⊗ N) f (P.2.β N).hom, ← evaluate_middle_assoc,
    ← comp_whiskerRight_assoc, test_eval P f]
  exact swap_elements P f g

theorem test_second :
    (α_ P.1.X X Y).hom ≫ test P (X ⊗ Y) ≫ A ◁ (α_ X Y P.1.X).hom ≫
      A ◁ X ◁ insertLeft A (Y ⊗ P.1.X) ≫ (eval₂) =
    (α_ P.1.X X Y).hom ≫ P.1.X ◁ pair f g ≫ q P.1 (M ⊗ N) ≫ swap P (M ⊗ N) ≫
      (α_ M N P.1).hom.hom := by
  rw [← whiskerLeft_comp_assoc A (X ◁ insertLeft A (Y ⊗ P.1.X)), ← whiskerLeft_comp, evaluate_insert]
  change _ ≫ _ ≫ _ ≫ A ◁ X ◁ front N g P.1 ≫ _ = _
  rw [← evaluate_pair, test_eval_assoc]

theorem test_product (X Y : C) :
    test P X ▷ Y ≫ (α_ A (X ⊗ P.1.X) Y).hom ≫ A ◁ (α_ X P.1.X Y).hom ≫
      A ◁ X ◁ test P Y =
    (α_ P.1.X X Y).hom ≫ test P (X ⊗ Y) ≫ A ◁ (α_ X Y P.1.X).hom ≫
      A ◁ X ◁ insertLeft A (Y ⊗ P.1.X) := by
  let j := freeBimodUnit A X
  let k := freeBimodUnit A Y
  apply (cancel_mono (A ◁ X ◁ evaluate P.1 k ≫ evaluate (freeBimod A Y ⊗ P.1) j)).mp
  simp only [assoc]
  exact (test_first P j k).trans (test_second P j k).symm

end CatLib.BimoduleCenter

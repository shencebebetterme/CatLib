/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:20:57 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.RecoveredIso
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The hexagon on coinvariants

The product test gives the two routes followed by the same insertion
of the algebra unit between the two objects. The final cancellation is
isolated from the construction of the crossing.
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

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]
variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]
variable (P : Center (Modules A))
variable (X Y : C)

theorem product_left :
    (inclusion P ▷ X) ▷ Y ≫ test P X ▷ Y ≫ (α_ A (X ⊗ P.1.X) Y).hom ≫
      A ◁ (α_ X P.1.X Y).hom ≫ A ◁ X ◁ test P Y =
    recovered P X ▷ Y ≫ (α_ X (fixed P) Y).hom ≫ X ◁ recovered P Y ≫
      X ◁ Y ◁ inclusion P ≫ X ◁ insertLeft A (Y ⊗ P.1.X) ≫
        insertLeft A (X ⊗ (A ⊗ (Y ⊗ P.1.X))) := by
  rw [← comp_whiskerRight_assoc, recovered_test, comp_whiskerRight, comp_whiskerRight,
    assoc, assoc, insert_tensor_assoc, reassoc_of% insertLeft_natural, insertLeft_natural,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, recovered_test,
    whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]

theorem product_right :
    (inclusion P ▷ X) ▷ Y ≫ (α_ P.1.X X Y).hom ≫ test P (X ⊗ Y) ≫
      A ◁ (α_ X Y P.1.X).hom ≫ A ◁ X ◁ insertLeft A (Y ⊗ P.1.X) =
    (α_ (fixed P) X Y).hom ≫ recovered P (X ⊗ Y) ≫
      (α_ X Y (fixed P)).hom ≫ X ◁ Y ◁ inclusion P ≫ X ◁ insertLeft A (Y ⊗ P.1.X) ≫
        insertLeft A (X ⊗ (A ⊗ (Y ⊗ P.1.X))) := by
  rw [associator_naturality_left_assoc, recovered_test_assoc, reassoc_of% insertLeft_natural,
    insertLeft_natural, associator_naturality_right_assoc]

/-- The hexagon requires cancellation of one unit insertion in the
middle. The other cancellations follow from faithful flatness. -/
theorem recovered_product (h : Mono (X ◁ insertLeft A (Y ⊗ P.1.X))) :
    recovered P (X ⊗ Y) =
      (α_ (fixed P) X Y).inv ≫ recovered P X ▷ Y ≫ (α_ X (fixed P) Y).hom ≫
        X ◁ recovered P Y ≫ (α_ X Y (fixed P)).inv := by
  have e := (inclusion P ▷ X) ▷ Y ≫= test_product P X Y
  rw [product_left, product_right] at e
  have m : Mono (X ◁ Y ◁ inclusion P) := by
    rw [show X ◁ Y ◁ inclusion P = (α_ X Y (fixed P)).inv ≫
      (X ⊗ Y) ◁ inclusion P ≫ (α_ X Y P.1.X).hom by
        rw [associator_naturality_right, Iso.inv_hom_id_assoc]]
    infer_instance
  apply (cancel_epi (α_ (fixed P) X Y).hom).mp
  apply (cancel_mono (α_ X Y (fixed P)).hom).mp
  apply (cancel_mono (X ◁ Y ◁ inclusion P)).mp
  apply (cancel_mono (X ◁ insertLeft A (Y ⊗ P.1.X))).mp
  apply (cancel_mono (insertLeft A (X ⊗ (A ⊗ (Y ⊗ P.1.X))))).mp
  simp only [assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  exact e.symm

end CatLib.BimoduleCenter

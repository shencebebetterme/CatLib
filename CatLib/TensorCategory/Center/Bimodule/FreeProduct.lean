/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:09:43 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Generators
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Balanced products with a free module on either side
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

open MonObj

variable (P : Modules A) {X : C} (i : X ⟶ P.X) (N : Modules A)

section Front
variable [IsIso (rightLift P i)]

section
omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

def frontMap : P.X ⊗ N.X ⟶ X ⊗ N.X :=
  inv (rightLift P i) ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ N.actLeft

@[reassoc] theorem frontMap_ext :
    rightLift P i ▷ N.X ≫ frontMap P i N =
      (α_ X A N.X).hom ≫ X ◁ N.actLeft := by
  rw [frontMap, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, id_comp]

theorem frontMap_balanced :
    P.actRight ▷ N.X ≫ frontMap P i N =
      ((α_ P.X A N.X).hom ≫ P.X ◁ N.actLeft) ≫ frontMap P i N := by
  apply (cancel_epi ((rightLift P i ▷ A) ▷ N.X)).mp
  rw [← comp_whiskerRight_assoc, ← rightLift_linear, comp_whiskerRight, assoc,
    frontMap_ext, assoc (α_ _ _ _).hom, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, frontMap_ext]
  unfold right
  have h : μ[A] ▷ N.X ≫ N.actLeft =
      (α_ A A N.X).hom ≫ A ◁ N.actLeft ≫ N.actLeft := N.left_assoc
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (μ[A] ▷ N.X ≫ N.actLeft) := by monoidal
    _ = _ := by rw [h]; monoidal

end

instance front_iso : IsIso (front P i N) := by
  let f : (P ⊗ N).X ⟶ X ⊗ N.X := coequalizer.desc _ (frontMap_balanced P i N)
  have h : q P N ≫ f = frontMap P i N := coequalizer.π_desc ..
  refine ⟨f, ?_, (cancel_epi (q P N)).mp ?_⟩
  · rw [front, assoc, h]
    nth_rw 1 [← rightLift_insert P i]
    rw [comp_whiskerRight, assoc, frontMap_ext]
    have u : η[A] ▷ N.X ≫ N.actLeft = (λ_ N.X).hom := N.one_actLeft
    unfold Frobenius.Hochschild.insert
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (η[A] ▷ N.X ≫ N.actLeft) := by monoidal
      _ = _ := by rw [u]; monoidal
  · rw [← assoc, h, comp_id]
    apply (cancel_epi (rightLift P i ▷ N.X)).mp
    rw [frontMap_ext_assoc, rightLift_q]

end Front

section Back
variable [IsIso (leftLift A P i)]

section
omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

def backMap : N.X ⊗ P.X ⟶ N.X ⊗ X :=
  N.X ◁ inv (leftLift A P i) ≫ (α_ N.X A X).inv ≫ N.actRight ▷ X

@[reassoc] theorem backMap_ext :
    N.X ◁ leftLift A P i ≫ backMap P i N =
      (α_ N.X A X).inv ≫ N.actRight ▷ X := by
  rw [backMap, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, id_comp]

theorem backMap_balanced :
    N.actRight ▷ P.X ≫ backMap P i N =
      ((α_ N.X A P.X).hom ≫ N.X ◁ P.actLeft) ≫ backMap P i N := by
  apply (cancel_epi ((N.X ⊗ A) ◁ leftLift A P i)).mp
  rw [whisker_exchange_assoc, backMap_ext, assoc (α_ _ _ _).hom,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← leftLift_linear,
    whiskerLeft_comp, assoc, backMap_ext]
  unfold freeLeft
  have h : N.X ◁ μ[A] ≫ N.actRight =
      (α_ N.X A A).inv ≫ N.actRight ▷ A ≫ N.actRight := N.right_assoc
  calc
    _ = 𝟙 _ ⊗≫ ((α_ N.X A A).inv ≫ N.actRight ▷ A ≫ N.actRight) ▷ X := by monoidal
    _ = _ := by rw [← h]; monoidal

end

instance back_iso : IsIso (back P i N) := by
  let f : (N ⊗ P).X ⟶ N.X ⊗ X := coequalizer.desc _ (backMap_balanced P i N)
  have h : q N P ≫ f = backMap P i N := coequalizer.π_desc ..
  refine ⟨f, ?_, (cancel_epi (q N P)).mp ?_⟩
  · rw [back, assoc, h]
    nth_rw 1 [← leftLift_insert P i]
    rw [whiskerLeft_comp, assoc, backMap_ext]
    have u : N.X ◁ η[A] ≫ N.actRight = (ρ_ N.X).hom := N.actRight_one
    unfold insertLeft
    calc
      _ = 𝟙 _ ⊗≫ (N.X ◁ η[A] ≫ N.actRight) ▷ X := by monoidal
      _ = _ := by rw [u]; monoidal
  · rw [← assoc, h, comp_id]
    apply (cancel_epi (N.X ◁ leftLift A P i)).mp
    rw [backMap_ext_assoc, leftLift_q]

end Back

end CatLib.BimoduleCenter

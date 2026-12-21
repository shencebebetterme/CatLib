/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:14:13 +08:00
-/
/-
The interchange proofs adapt Mathlib.CategoryTheory.Monoidal.Braided.Basic.
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import CatLib.TensorCategory.RelativeModular.ModuleFormula

/-! # Interchange with a central tensor factor

Only the two middle factors cross. The two associativity calculations
parallel the tensor functor identities in Mathlib's Monoidal.Braided.Basic,
with the individual crossings supplied independently.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [MonoidalCategory C]

def cross (X : C) {Y H : C} (b : Y ⊗ H ⟶ H ⊗ Y) (Z : C) :
    (X ⊗ Y) ⊗ (H ⊗ Z) ⟶ (X ⊗ H) ⊗ (Y ⊗ Z) :=
  (α_ X Y _).hom ≫ X ◁ (α_ Y H Z).inv ≫ X ◁ b ▷ Z ≫
    X ◁ (α_ H Y Z).hom ≫ (α_ X H _).inv

def twice {Y H : C} (b : Y ⊗ H ⟶ H ⊗ Y) : Y ⊗ (H ⊗ H) ⟶ (H ⊗ H) ⊗ Y :=
  (α_ Y H H).inv ≫ b ▷ H ≫ (α_ H Y H).hom ≫ H ◁ b ≫ (α_ H H Y).inv

@[reassoc] theorem cross_nat {X Y H Z X' Y' H' Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : H ⟶ H') (k : Z ⟶ Z')
    {a : Y ⊗ H ⟶ H ⊗ Y} {b : Y' ⊗ H' ⟶ H' ⊗ Y'}
    (w : (g ⊗ₘ h) ≫ b = a ≫ (h ⊗ₘ g)) :
    ((f ⊗ₘ g) ⊗ₘ (h ⊗ₘ k)) ≫ cross X' b Z' =
      cross X a Z ≫ ((f ⊗ₘ h) ⊗ₘ (g ⊗ₘ k)) := by
  unfold cross
  simp_rw [← id_tensorHom, ← tensorHom_id]
  slice_lhs 1 2 => rw [associator_naturality]
  slice_lhs 2 3 =>
    rw [tensorHom_comp_tensorHom,comp_id f,← id_comp f,associator_inv_naturality,
      ← tensorHom_comp_tensorHom]
  slice_lhs 3 4 =>
    rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,comp_id f,← id_comp f,
      comp_id k,← id_comp k,w,← tensorHom_comp_tensorHom,← tensorHom_comp_tensorHom]
  slice_lhs 4 5 =>
    rw [tensorHom_comp_tensorHom,comp_id f,← id_comp f,associator_naturality,
      ← tensorHom_comp_tensorHom]
  slice_lhs 5 6 => rw [associator_inv_naturality]
  simp only [assoc]

@[reassoc] theorem cross_left {X Y X' Y' H : C} (Z : C) (f : X ⟶ X') (g : Y ⟶ Y')
    {a : Y ⊗ H ⟶ H ⊗ Y} {b : Y' ⊗ H ⟶ H ⊗ Y'}
    (w : g ▷ H ≫ b = a ≫ H ◁ g) :
    (f ⊗ₘ g) ▷ (H ⊗ Z) ≫ cross X' b Z =
      cross X a Z ≫ (f ▷ H ⊗ₘ g ▷ Z) := by
  simpa using cross_nat f g (𝟙 H) (𝟙 Z) (a := a) (b := b) (by simpa)

@[reassoc] theorem cross_right (X Y : C) {H Z H' Z' : C} (h : H ⟶ H') (k : Z ⟶ Z')
    {a : Y ⊗ H ⟶ H ⊗ Y} {b : Y ⊗ H' ⟶ H' ⊗ Y}
    (w : Y ◁ h ≫ b = a ≫ h ▷ Y) :
    (X ⊗ Y) ◁ (h ⊗ₘ k) ≫ cross X b Z' =
      cross X a Z ≫ (X ◁ h ⊗ₘ Y ◁ k) := by
  simpa using cross_nat (𝟙 X) (𝟙 Y) h k (a := a) (b := b) (by simpa)

variable {H : C} (b : ∀ Y : C, Y ⊗ H ⟶ H ⊗ Y)
    (hex : ∀ X Y, b (X ⊗ Y) =
      (α_ _ _ _).hom ≫ X ◁ b Y ≫ (α_ _ _ _).inv ≫ b X ▷ Y ≫ (α_ _ _ _).hom)

include hex in
@[reassoc] theorem rows (X Y Z : C) :
    cross (X ⊗ Y) (twice (b Z)) H ≫ cross X (b Y) H ▷ (Z ⊗ H) ≫
        (α_ (X ⊗ H) (Y ⊗ H) (Z ⊗ H)).hom =
      ((α_ X Y Z).hom ⊗ₘ (α_ H H H).hom) ≫
        cross X (b (Y ⊗ Z)) (H ⊗ H) ≫ (X ⊗ H) ◁ cross Y (b Z) H := by
  unfold cross twice
  calc
    _ = 𝟙 _ ⊗≫ X ◁ Y ◁ b Z ▷ H ▷ H ⊗≫
      X ◁ ((Y ⊗ H) ◁ b Z ≫ b Y ▷ (H ⊗ Z)) ▷ H ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange,hex]; monoidal

include hex in
@[reassoc] theorem columns (X Y : C) :
    cross X (b Y) H ▷ (H ⊗ H) ≫ cross (X ⊗ H) (b (Y ⊗ H)) H ≫
        ((α_ X H H).hom ⊗ₘ (α_ Y H H).hom) =
      (α_ (X ⊗ Y) (H ⊗ H) (H ⊗ H)).hom ≫
        (X ⊗ Y) ◁ cross H (b H) H ≫ cross X (twice (b Y)) (H ⊗ H) := by
  unfold cross twice
  rw [hex]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (b Y ▷ (H ⊗ H) ≫ (H ⊗ Y) ◁ b H) ▷ H ⊗≫
      X ◁ H ◁ b Y ▷ H ▷ H ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end CatLib.CentralHopf

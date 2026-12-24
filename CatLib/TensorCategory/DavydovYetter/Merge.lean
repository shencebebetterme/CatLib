/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:07:55 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Prepend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Compatibility of reassociation with an adjacent multiplication
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

open Functor.LaxMonoidal Functor.OplaxMonoidal
variable {n : ℕ} {P R Q P' R' P'' R'' W : D}

variable [MonoidalCategory C] [F.Monoidal]

theorem prepend_merge (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (X Y : C)
    (t : Family F n (P ⊗ F.obj (X ⊗ Y)) (R ⊗ F.obj (X ⊗ Y)) Q) :
    prepend W ((a ▷ F.obj X ≫ (α_ W P _).hom) ▷ F.obj Y ≫ (α_ W _ _).hom)
      ((α_ W _ _).inv ≫ ((α_ W R _).inv ≫ b ▷ F.obj X) ▷ F.obj Y)
      (change ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
        (R ◁ δ F X Y ≫ (α_ R _ _).inv) t) =
    change ((α_ P' (F.obj X) (F.obj Y)).hom ≫ P' ◁ μ F X Y)
      (R' ◁ δ F X Y ≫ (α_ R' _ _).inv)
      (prepend W (a ▷ _ ≫ (α_ W P _).hom) ((α_ W R _).inv ≫ b ▷ _) t) := by
  rw [prepend_change, change_prepend]
  refine congrArg₂ (fun u v => prepend W u v t) ?_ ?_
  · rw [assoc, assoc, whisker_exchange_assoc]
    monoidal
  · simp only [assoc]
    rw [← whisker_exchange_assoc b, ← associator_inv_naturality_right_assoc]
    monoidal

end CatLib.DavydovYetter.Bar

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:36:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SeparableFrobenius
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Separable Frobenius monoidal functors preserve exact pairings

The mixed associativity identities reduce both triangle identities to those of
the original pairing. This includes every strong monoidal functor.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]
  (X Y : C) [ExactPairing X Y]

/-- Applying `F` to a pairing gives `F(X) ⊣ F(Y)` with cup and cap transported
by the lax and oplax structures of `F`. -/
@[instance_reducible] def mapExactPairing : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  evaluation_coevaluation' := by
    have h := congrArg (fun f => ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map f ≫
      δ F X (𝟙_ C) ≫ F.obj X ◁ η F) (ExactPairing.evaluation_coevaluation X Y)
    simpa only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      IsSeparableFrobenius.frobenius_assoc, μ_natural_left_assoc, δ_natural_right_assoc,
      Functor.map_comp, Functor.LaxMonoidal.left_unitality,
      Functor.OplaxMonoidal.right_unitality] using h
  coevaluation_evaluation' := by
    have h := congrArg (fun f => F.obj Y ◁ ε F ≫ μ F Y (𝟙_ C) ≫ F.map f ≫
      δ F (𝟙_ C) Y ≫ η F ▷ F.obj Y) (ExactPairing.coevaluation_evaluation X Y)
    simpa only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      IsSeparableFrobenius.frobenius_inv_assoc, μ_natural_right_assoc, δ_natural_left_assoc,
      Functor.map_comp, Functor.LaxMonoidal.right_unitality,
      Functor.OplaxMonoidal.left_unitality] using h

end CatLib

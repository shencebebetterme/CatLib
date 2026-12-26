/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
/-
Adjunctions which are images of exact pairings, and commutations past them.
-/
public import CatLib.CategoryTheory.Bicategory.ConjugateLoop
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.HigherCategory.Cobordism.DimensionTwo.Bend
public import Mathlib.CategoryTheory.Bicategory.End

@[expose] public section
/-! # Adjunctions from exact pairings -/

open CategoryTheory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FieldTheoryResults.Spherical

universe w v u v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

section

open Bicategory
open scoped Bicategory

end

section Monoidal

open MonoidalCategory

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {E : Type*} [Category E]
  [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] (X Y X₂ Y₂ : D) [ExactPairing X Y]
  [ExactPairing X₂ Y₂]

end Monoidal

section Image

open MonoidalCategory
open Bicategory (conjugateEquiv)

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (F : D ⥤ (a ⟶ a)) [F.Monoidal]
  (X Y : D) [ExactPairing X Y]

/-- The adjunction of the image of an exact pairing. -/
def imageAdjunction : Bicategory.Adjunction (F.obj X) (F.obj Y) where
  unit := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  counit := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  left_triangle := by
    have h := (CatLib.mapExactPairing F X Y).evaluation_coevaluation'
    refine Eq.trans ?_ h
    change _ = (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F)
    simp [Bicategory.leftZigzag, bicategoricalComp]
  right_triangle := by
    have h := (CatLib.mapExactPairing F X Y).coevaluation_evaluation'
    refine Eq.trans ?_ h
    change _ = _ ◁ (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (α_ _ _ _).inv ≫
      (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) ▷ _
    simp [Bicategory.rightZigzag, bicategoricalComp]

variable {X₂ Y₂ : D} [ExactPairing X₂ Y₂]

end Image

end FieldTheoryResults.Spherical

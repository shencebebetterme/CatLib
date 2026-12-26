/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Duals and monoidal natural transformations: a monoidal natural transformation between
monoidal functors is invertible at every object that has a dual.
-/
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section
/-! # Monoidal natural transformations and duals -/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace ExactPairing

variable {A B A' B' : D} [ExactPairing A B] [ExactPairing A' B']

end ExactPairing

namespace Functor.Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (F : C ⥤ D) [F.Monoidal]

/-- The image under a monoidal functor of the first zigzag identity of an exact pairing, with
the structure isomorphisms of the functor cancelled at both ends. -/
@[reassoc]
theorem map_coevaluation_evaluation (X Y : C) [ExactPairing X Y] :
    F.obj Y ◁ F.map (η_ X Y) ≫ F.obj Y ◁ δ F X Y ≫ (α_ _ _ _).inv ≫ μ F Y X ▷ F.obj Y ≫
      F.map (ε_ X Y) ▷ F.obj Y =
    F.obj Y ◁ η F ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ F.obj Y := by
  have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
  simp only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
    map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc] at h
  rw [← cancel_epi (δ F Y (𝟙_ C)), ← cancel_mono (μ F (𝟙_ C) Y)]
  simpa using h

/-- The image under a monoidal functor of the second zigzag identity of an exact pairing, with
the structure isomorphisms of the functor cancelled at both ends. -/
@[reassoc]
theorem map_evaluation_coevaluation (X Y : C) [ExactPairing X Y] :
    F.map (η_ X Y) ▷ F.obj X ≫ δ F X Y ▷ F.obj X ≫ (α_ _ _ _).hom ≫ F.obj X ◁ μ F Y X ≫
      F.obj X ◁ F.map (ε_ X Y) =
    η F ▷ F.obj X ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ F.obj X ◁ ε F := by
  have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
  simp only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator,
    map_leftUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc] at h
  rw [← cancel_epi (δ F (𝟙_ C) X), ← cancel_mono (μ F X (𝟙_ C))]
  simpa using h

/-- A monoidal functor carries an exact pairing `(X, Y)` to an exact pairing
`(F.obj X, F.obj Y)`, whose coevaluation and evaluation are the images of those of `(X, Y)`
composed with the structure isomorphisms of `F`. -/
@[reducible]
def mapExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [map_coevaluation_evaluation_assoc]
    simp
  evaluation_coevaluation' := by
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [map_evaluation_coevaluation_assoc]
    simp

end Functor.Monoidal

namespace Functor.Braided

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

end Functor.Braided

namespace NatTrans.IsMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

end NatTrans.IsMonoidal

namespace LaxMonoidalFunctor

end LaxMonoidalFunctor

end CategoryTheory

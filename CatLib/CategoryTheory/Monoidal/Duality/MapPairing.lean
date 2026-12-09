module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Strong monoidal functors preserve exact pairings

The tensor and unit comparisons carry a cup and cap in `C` to a cup and cap in `D`.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y]

/-- Applying `F` to a pairing gives `F(X) ⊣ F(Y)` with cup and cap transported
by the strong monoidal structure of `F`. -/
@[instance_reducible] def mapExactPairing : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  evaluation_coevaluation' := by
    have h := congrArg (fun f => ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map f ≫
      δ F X (𝟙_ C) ≫ F.obj X ◁ η F) (ExactPairing.evaluation_coevaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
      Functor.Monoidal.μ_δ_assoc] at h
    simpa using h
  coevaluation_evaluation' := by
    have h := congrArg (fun f => F.obj Y ◁ ε F ≫ μ F Y (𝟙_ C) ≫ F.map f ≫
      δ F (𝟙_ C) Y ≫ η F ▷ F.obj Y) (ExactPairing.coevaluation_evaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc] at h
    simpa using h

end CatLib

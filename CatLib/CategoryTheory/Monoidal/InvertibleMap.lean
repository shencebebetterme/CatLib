/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:44:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleObjects
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Tensor-invertible objects under strong monoidal functors -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A strong monoidal functor carries a two-sided tensor inverse to a
two-sided tensor inverse, using its tensorators and unit constraint. -/
theorem IsTensorInvertible.map {X : C} (hx : IsTensorInvertible X)
    (F : C ⥤ D) [F.Monoidal] : IsTensorInvertible (F.obj X) := by
  obtain ⟨Y, ⟨e⟩, ⟨f⟩⟩ := hx
  exact ⟨F.obj Y,
    ⟨Functor.Monoidal.μIso F X Y ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩,
    ⟨Functor.Monoidal.μIso F Y X ≪≫ F.mapIso f ≪≫ (Functor.Monoidal.εIso F).symm⟩⟩

end CatLib

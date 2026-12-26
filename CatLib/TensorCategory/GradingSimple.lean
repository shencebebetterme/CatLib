/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simple objects of a graded category are homogeneous.
-/
public import CatLib.TensorCategory.Grading.Laws
public import Mathlib.CategoryTheory.Preadditive.Schur

@[expose] public section
/-! # Simple objects are homogeneous -/

namespace CatLib.TensorCategory

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- A non-zero morphism between homogeneous objects forces their degrees to agree. -/
theorem eq_of_hom_ne_zero {x y : G} {X Y : C} (hX : γ.component x X) (hY : γ.component y Y)
    {f : X ⟶ Y} (hf : f ≠ 0) : x = y := by
  by_contra hxy
  exact hf (γ.eq_zero_of_ne hxy hX hY f)

end Grading

end CatLib.TensorCategory

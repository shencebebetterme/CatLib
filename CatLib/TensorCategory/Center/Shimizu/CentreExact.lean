/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Drinfeld centre of an abelian rigid category is abelian with exact forgetful functor.
-/
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.TensorCategory.Center.Fusion
public import Mathlib.CategoryTheory.Preadditive.LeftExact

@[expose] public section
/-!
# The centre of an abelian rigid category

For an abelian rigid monoidal category with additive tensor product the Drinfeld centre, with
the addition of morphisms of the category, is abelian, and the forgetful functor preserves
finite limits and finite colimits: kernels and cokernels are those of the category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- The centre of an abelian rigid category, with the addition of the category, is abelian, and
the forgetful functor is exact. -/
theorem exists_abelian_and_exact_forget :
    (∃ a : Abelian (Center C), a.toPreadditive = Center.instPreadditive_catLib) ∧
      PreservesFiniteLimits (Center.forget C) ∧ PreservesFiniteColimits (Center.forget C) := by
  let abZ : Abelian (Center C) := inferInstance
  have hp : abZ.toPreadditive = (Center.instPreadditive_catLib : Preadditive (Center C)) := by
    apply Preadditive.ext
    funext X Y
    apply AddCommGroup.ext
    rfl
  exact ⟨⟨abZ, hp⟩, inferInstanceAs (PreservesFiniteLimits (Center.forget C)),
    inferInstanceAs (PreservesFiniteColimits (Center.forget C))⟩

end Center

end CatLib.TensorCategory

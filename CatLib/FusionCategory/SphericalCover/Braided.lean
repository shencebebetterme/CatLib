/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The braiding of the spherical cover of a braided monoidal category.
-/
public import CatLib.TensorCategory.Pivotal.BraidedMate
public import CatLib.FusionCategory.SphericalCover.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport

@[expose] public section
/-! # The braiding of the spherical cover -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The left mate of the braiding of `X` and `Y`, with respect to the tensor pairings, is the
braiding of the duals. -/
theorem leftMate_braiding (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y] :
    leftMate (X ⊗ Y) (Y' ⊗ X') (Y ⊗ X) (X' ⊗ Y') (β_ X Y).hom = (β_ X' Y').hom := by
  rw [← rightMate_braiding X' X Y' Y, leftMate_rightMate]

/-- The two mates of a braiding, with respect to the tensor pairings of two-sided duals,
agree. -/
theorem matesAgree_braiding (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X]
    [ExactPairing Y Y'] [ExactPairing Y' Y] :
    MatesAgree (X ⊗ Y) (Y' ⊗ X') (Y ⊗ X) (X' ⊗ Y') (β_ X Y).hom :=
  (rightMate_braiding X X' Y Y').trans (leftMate_braiding X X' Y Y').symm

end Pivotal

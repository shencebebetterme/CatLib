/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The spherical cover of a monoidal category: objects with a two-sided dual for which the two
traces agree, and the morphisms whose two mates agree.
-/
public import CatLib.TensorCategory.Pivotal.DualFamily
public import CatLib.FusionCategory.Dimension.SquaredNorm.Twist
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section
/-! # The spherical cover of a monoidal category -/

open CategoryTheory MonoidalCategory Pivotal

universe w v u

namespace CatLib.TensorCategory

section LeftMate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X X' Y Y' : C} [ExactPairing X' X] [ExactPairing Y' Y]

/-- Two morphisms with the same right mate are equal. -/
theorem rightMate_injective {f g : Y' ⟶ X'}
    (h : rightMate Y' Y X' X f = rightMate Y' Y X' X g) : f = g := by
  rw [← leftMate_rightMate Y' Y X' X f, ← leftMate_rightMate Y' Y X' X g, h]

variable [Preadditive C] [MonoidalPreadditive C]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

end LeftMate

section Agree

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- The two mates of a morphism agree exactly when the morphism is its own double mate. -/
theorem matesAgree_iff_twist (f : X ⟶ Y) :
    MatesAgree X X' Y Y' f ↔ SquaredNorm.twist X X' Y Y' f = f := by
  unfold MatesAgree SquaredNorm.twist
  constructor
  · intro h
    rw [h, rightMate_leftMate]
  · intro h
    apply rightMate_injective (X := X) (Y := Y)
    rw [h, rightMate_leftMate]

variable [Preadditive C] [MonoidalPreadditive C]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

end Agree

end CatLib.TensorCategory

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
/-!
# The reverse of a braided category

The reverse `C̃` of a braided category `C` is the monoidal category `C` with the braiding that
crosses `X` past `Y` by the inverse of the braiding of `Y` past `X`. It is Mathlib's
`reverseBraiding`, named here as the braided category.

## Main definitions

* `CatLib.FusionCategory.reverseBraidedCategory C`: the reverse braided category.
-/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe v u

/-- The reverse braided category `C̃` of a braided category `C`: the same category with the same
monoidal structure, in which the braiding of `X` past `Y` is the inverse of the braiding in `C` of
`Y` past `X`.

-/
abbrev reverseBraidedCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : BraidedCategory C :=
  reverseBraiding C

end CatLib.FusionCategory

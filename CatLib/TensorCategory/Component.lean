/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.ObjectProperty.Basic

@[expose] public section
/-!
# Component subcategories of a monoidal category

When the unit object of a monoidal category `C` is a direct sum `⨁ 𝟙ᵢ` with projectors `pᵢ`,
the category splits into the component subcategories `Cᵢⱼ = 𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ`.  An object lies in
`Cᵢⱼ` exactly when `pᵢ` acts on it as the identity from the left and `pⱼ` from the right, and
this is the form in which the component subcategories are defined here: it needs no choice
of images and makes sense for any two endomorphisms of the unit object.

* `CatLib.TensorCategory.componentSubcategory p q`: the component subcategory cut out by two
  endomorphisms `p`, `q` of the unit object.
-/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The component subcategory of a monoidal category `C` cut out by two endomorphisms `p`, `q`
of the unit object: the objects `X` on which `p` acts as the identity from the left
(`p ▷ X` is the identity of `𝟙_ C ⊗ X`) and `q` acts as the identity from the right
(`X ◁ q` is the identity of `X ⊗ 𝟙_ C`).

When `p` and `q` are idempotents with images `𝟙ₚ` and `𝟙_q`, direct summands of the unit
object, these are the objects isomorphic to `𝟙ₚ ⊗ Y ⊗ 𝟙_q` for some `Y`: the component
`𝟙ₚ ⊗ C ⊗ 𝟙_q` of the decomposition of `C` along a decomposition of its unit object.

Convention: `componentSubcategory pᵢ pⱼ` is `Cᵢⱼ = 𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ` in the equivalent form `pᵢ ⊗ id_X = id` and `id_X ⊗ pⱼ = id`, which names no images and is stated for all endomorphisms of the unit; the first argument acts from the left.

See more: egno-tensor-categories p.86 -/
def componentSubcategory (p q : 𝟙_ C ⟶ 𝟙_ C) : ObjectProperty C :=
  fun X => p ▷ X = 𝟙 (𝟙_ C ⊗ X) ∧ X ◁ q = 𝟙 (X ⊗ 𝟙_ C)

end CatLib.TensorCategory

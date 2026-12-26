/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.TwoCategory.Gray.ActionBraiding
public import CatLib.TwoCategory.Classification.GrayCat

@[expose] public section
/-!
# The endomorphisms of the unit of a linear Gray category

The 1-morphisms from the unit of an object to itself and the 2-morphisms between them form a
braided monoidal category, the tensor product being composition.

## Main definitions

* `CatLib.TwoCategory.LinearGrayCat.tensorActions D i`: the Gray monoid of 1-endomorphisms of `i`.
* `CatLib.TwoCategory.LinearGrayCat.EndUnit D i`: the category of the endomorphisms of the unit of
  `i`, with composition as tensor product.
* `CatLib.TwoCategory.LinearGrayCat.endUnitBraided D i`: its braiding by the inverse interchange, which
  makes it the braided category `Ω`.
-/

universe w u

open CategoryTheory Bicategory

namespace CatLib.TwoCategory

variable {k : Type w} [Field k]

namespace LinearGrayCat

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι)

/-- The Gray monoid of 1-endomorphisms of an object. -/
def tensorActions (i : ι) : TensorActions (D.hom i i) where
  tensorObj a b := D.tensor a b
  tensorUnit := D.unit i
  tensorObj_assoc := D.tensor_assoc
  tensorObj_unit_left := D.unit_tensor
  tensorObj_unit_right := D.tensor_unit
  actLeft a := (D.left a).toStrictHomAction
  actRight b := (D.right b).toStrictHomAction
  tensorLeft_unit := D.left_unit
  tensorRight_unit := D.right_unit
  tensorLeft_tensorLeft := D.left_tensor
  tensorRight_tensorRight := D.right_tensor
  tensorLeft_tensorRight := D.left_right
  interchanger := D.interchange
  interchanger_naturality_left := D.interchange_natural_left
  interchanger_naturality_right := D.interchange_natural_right
  interchanger_comp_left := D.interchange_comp_left
  interchanger_comp_right := D.interchange_comp_right
  tensorLeft_interchange := D.left_interchange
  tensorRight_interchange := D.right_interchange
  interchanger_middle := D.middle_interchange

/-- The endomorphism category of the unit of the object `i`: the 1-morphisms from the unit to
itself and the 2-morphisms between them.

See more: dhjnppry-classification-fusion-2 p.9
See more: standard textbooks
Convention: the carrier of the braided category `Ω`: morphisms are the 2-cells, by the hom category; monoidal by composition, in diagrammatic order, and braided by the inverse interchange at the swapped pair (`endUnitBraided`), so that a delooping gives back its braided category. -/
abbrev EndUnit (i : ι) : Type u := D.unit i ⟶ D.unit i

/-- The braided category `Ω` of endomorphisms of the unit of `i`: on the monoidal category of
`D.EndUnit i`, whose tensor product is composition, the braiding `z ⊗ z' ≅ z' ⊗ z` is the inverse
of the interchange of `z'` and `z`.

In the order of functions this 2-morphism is the interchange isomorphism
`(z' ⊗ 1) ∘ (1 ⊗ z) ≅ (1 ⊗ z) ∘ (z' ⊗ 1)` of `z'` and `z` itself.  Composition in that order, with
this isomorphism as the braiding of `z'` and `z`, gives the same braided category, up to a braided
equivalence that is the identity on objects and on morphisms.

See more: dhjnppry-classification-fusion-2 p.9
See more: douglas-reutter-fusion-2-categories-4-manifolds p.45
See more: standard textbooks
Convention: composition is in diagrammatic order and `D.interchange f g` runs from `(f ⊗ 1) ≫ (1 ⊗ g)` to `(1 ⊗ g) ≫ (f ⊗ 1)`; of the two braidings that the interchange gives, the one with `β_ z z'` the inverse interchange of `z'` and `z` is taken, so that a delooping gives back its braided category. -/
instance endUnitBraided (i : ι) : BraidedCategory (D.EndUnit i) :=
  @reverseBraiding _ _ _ (D.tensorActions i).endUnitInterchangeBraided

end LinearGrayCat

end CatLib.TwoCategory

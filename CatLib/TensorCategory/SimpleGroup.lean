/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The group of isomorphism classes of simple objects of a pointed category, as a condition on
a family of objects indexed by a group.
-/
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Basic.Finite.Defs

@[expose] public section
/-!
# The group of simple objects

In a pointed fusion category, more generally in a pointed finite tensor category, the
isomorphism classes of simple objects form a finite group under the tensor product.  This file
says when a given group `G` is that group: the category is pointed, `G` is finite, and a family
of objects `x : G → C` lists the simple objects, once each up to isomorphism, and turns the
product of `G` into the tensor product.

* `CatLib.TensorCategory.IsGroupOfSimples x`: the family `x` identifies the finite group `G` with the
  isomorphism classes of simple objects of the pointed category `C`.

The definition is stated for a monoidal category with zero morphisms, as `CatLib.TensorCategory.IsPointed`
is; in a pointed finite tensor category there is exactly one such group up to isomorphism.
-/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- A family `x : G → C` of objects of a monoidal category, indexed by a group `G`, identifies
`G` with the group of isomorphism classes of simple objects of the pointed category `C` when
`C` is pointed (every simple object is invertible), `G` is finite, each `x g` is simple, each
simple object of `C` is isomorphic to `x g` for exactly one `g`, and `x g ⊗ x h ≅ x (g * h)`
for all `g` and `h`.  It follows that the unit object is simple and is `x 1`.

Convention: the group is written multiplicatively and the product `g * h` corresponds to `x g ⊗ x h` in this order; the category is any pointed monoidal category with zero morphisms and finitely many simple objects, of which pointed finite tensor categories are the source's case.

See more: egno-tensor-categories p.291
See more: dgno-braided-fusion-i p.18 -/
def IsGroupOfSimples {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
    {G : Type w} [Group G] (x : G → C) : Prop :=
  (∀ g : G, Simple (x g)) ∧ (∀ X : C, Simple X → ∃! g : G, Nonempty (X ≅ x g)) ∧
    (∀ g h : G, Nonempty (x g ⊗ x h ≅ x (g * h))) ∧ CatLib.IsPointedTensorCategory (C := C) ∧ Finite G

end CatLib.TensorCategory

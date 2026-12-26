/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Combinatorics.Quiver.Subquiver

@[expose] public section
universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
  SimplicialCategory Opposite

namespace SSet

/-- An edge `e` of a simplicial set `X` is *invertible* when there is an edge in the opposite
direction together with two `2`-simplices exhibiting both composites as degenerate edges. In an
∞-category (a quasicategory) these are the invertible morphisms: the morphisms with a right and a
left inverse, possibly different. In the nerve of a category they are the edges of isomorphisms.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.35.
See more: Ramero, ∞-Categories and Homotopical Algebra, Definition 2.5.4(iii)
Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.41.
See more: Ramero, ∞-Categories and Homotopical Algebra, Corollary 2.6.13(ii)
Convention: invertible morphism of Definition 1.5.1, in the form of Corollary 1.6.8 (one inverse for both sides; equivalent in an ∞-category); X is any simplicial set, where this form is the definition; it serves to form the cores which, levelwise, give the underlying (∞,1)-category of an (∞,2)-category. -/
def IsInvertibleEdge (X : SSet.{u}) (e : X _⦋1⦌) : Prop :=
  Nonempty (Edge.InvStruct (Edge.mk e rfl rfl))

end SSet

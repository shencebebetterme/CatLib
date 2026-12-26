/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A row presentation of a symmetric monoidal higher category presents every equivalent one.
-/
public import CatLib.HigherCategory.Infinity.Simplices
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import CatLib.HigherCategory.MonoWeakEquivalence
public import CatLib.HigherCategory.Infinity.NerveFibration
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
/-! # Row presentations do not see weak homotopy equivalences -/

universe u

open CategoryTheory Limits Opposite InfinityCat

namespace HigherCat

/-- The pushout of a monomorphism that is a weak homotopy equivalence is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_inr_of_isPushout {X Y B C : SSet.{u}} {f : X ⟶ Y} [Mono f] {g : X ⟶ B}
    {a : Y ⟶ C} {b : B ⟶ C} (sq : IsPushout f g a b) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence b :=
  isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ =>
    have := hf.hasLiftingProperty_pre i W
    sq.flip.hasLiftingProperty _

end HigherCat

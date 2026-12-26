/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SeparableAlgebra
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
/-!
# Condensable algebras in a braided linear monoidal category

An algebra `A` of a braided `k`-linear monoidal category is *condensable* when it is
commutative, separable and connected; connected means that the morphisms from the unit object
to `A` form a line.  Commutative separable algebras are also called étale.

* `CatLib.TensorCategory.IsCondensable k A`: the algebra object `A` is condensable.
-/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- An algebra object `A` of a braided `k`-linear monoidal category is condensable when it is

* commutative: the braiding `A ⊗ A ⟶ A ⊗ A` followed by the multiplication is the
  multiplication;
* separable: the multiplication `A ⊗ A ⟶ A` has a section that is a morphism of
  `A`-`A`-bimodules;
* connected: the `k`-vector space of morphisms from the unit object to `A` has dimension one.

See more: lan-kong-wen-modular-extensions p.9 -/
def IsCondensable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (A : C) [MonObj A] : Prop :=
  IsCommMonObj A ∧ IsSeparableAlgebra A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1

end CatLib.TensorCategory

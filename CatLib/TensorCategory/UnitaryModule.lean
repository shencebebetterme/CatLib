/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Unitary.Functor
public import CatLib.TensorCategory.Unitary.Action
/-
Dagger functors, unitary monoidal functors and unitary module categories.
-/
public import CatLib.FusionCategory.Unitarity.Linear
public import CatLib.TensorCategory.ModuleCategory.Properties
public import Mathlib.CategoryTheory.Monoidal.Functor

@[expose] public section
open CatLib
/-!
# Unitary functors and unitary module categories

The dagger of a `∗`-category is `CatLib.DaggerCategory`, and a unitary fusion category is
`CatLib.TensorCategory.IsUnitaryFusion`.  This file adds the notions that relate two dagger categories, or
a unitary fusion category and a dagger category on which it acts.

## Main definitions

* `CatLib.Unitary.PreservesDagger F`: the functor `F` commutes with the daggers.
* `CatLib.Unitary.IsUnitary F`: the monoidal functor `F` is a dagger functor whose
  structure isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` and `𝟙 ≅ F 𝟙` are unitary.
* `CatLib.TensorCategory.IsUnitaryModuleCategory C M`: the action of the unitary fusion category `C` on
  the dagger category `M` (Mathlib's `MonoidalLeftAction C M`) makes `M` a finite semisimple
  module category (`CatLib.TensorCategory.IsModuleCategory`, `CatLib.AdmitsFiniteAbelian`,
  `CatLib.HasSimpleBiproducts`), and it is unitary: the dagger of `M` is positive, as in a
  C*-category, the module product commutes with the daggers, and the associativity and unit
  constraints of the action are unitary.
-/

universe v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section Module

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- A dagger category `M` on which a unitary fusion category `C` acts is a **unitary module
category** over `C` (a `C`-module `∗`-category) when it is a finite semisimple module category
whose structure is compatible with the daggers.  That is: `M` is a module category over `C`
(`CatLib.TensorCategory.IsModuleCategory`: it is locally finite abelian and the module product is additive
and `ℂ`-linear on morphisms in each of its two variables and exact in the acting variable); `M`
is a finite abelian category (`CatLib.AdmitsFiniteAbelian`: locally finite, with enough
projective objects and finitely many simple objects up to isomorphism) and is semisimple
(`CatLib.HasSimpleBiproducts`); the dagger of `M` is positive; the module product of morphisms
commutes with the daggers, `(f ⊙ g)† = f† ⊙ g†`; and the associativity constraint
`(c ⊗ c') ⊙ m ≅ c ⊙ c' ⊙ m` and the unit constraint `𝟙 ⊙ m ≅ m` of the action are unitary: their
daggers are their inverses.

Positive means, as for the dagger of `C`, that `f ∘ f† = 0` only for `f = 0` and that `f† ∘ f`, for
every morphism `f : m ⟶ m'`, is also `g† ∘ g` for an endomorphism `g` of `m`
(`CatLib.IsCStarPositive`). So `M` is a C*-category, as `C` is, and the forms `⟨f, g⟩ 𝟙 = g† ∘ f`
on the morphisms out of a simple object are positive definite.

See more: lan-kong-wen-modular-extensions p.13 ; reutter-uniqueness-unitary-structure p.7
Convention: as on p.7 of Lan, Kong and Wen a module category is finite semisimple, its left action ℂ-bilinear and exact on morphisms; the ∗-laws are those of unitary fusion categories: dagger of products, unitary constraints, positivity as in C*-categories (Reutter p.7); p.13 prints the half f ∘ f† = 0 ⇒ f = 0. -/
class IsUnitaryModuleCategory (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]
    [Preadditive C] [Linear ℂ C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] [IsUnitaryFusion C]
    [Preadditive M] [Linear ℂ M] [DaggerCategory M] [DaggerLinear M] : Prop
    extends IsModuleCategory ℂ C M, Unitary.Modules.DaggerAction C M where
  finite_semisimple : AdmitsFiniteAbelian ℂ M ∧ HasSimpleBiproducts M
  positive : PositiveDagger M

end Module

end CatLib.TensorCategory

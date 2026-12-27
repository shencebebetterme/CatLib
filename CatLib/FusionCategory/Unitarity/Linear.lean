/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:06:44 +08:00
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Muger
public import CatLib.TensorCategory.Unitary.Coherence
public import CatLib.CategoryTheory.Dagger.Positive
public import CatLib.TensorCategory.Existence
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Complex.Basic

@[expose] public section
open CatLib
/-!
# Unitary structures on complex linear categories

A dagger on a complex linear category sends every morphism `f : X ⟶ Y` to an adjoint
morphism `f† : Y ⟶ X`, conjugate-linearly, reversing composition and squaring to the
identity.  A fusion category over `ℂ` with a dagger is unitary when the dagger is positive
and respects the tensor product and the structural isomorphisms; a braided one is unitary
when, in addition, the braiding is a unitary isomorphism, and unitary modular when moreover
only the multiples of the unit object are transparent.

## Main definitions

* `CatLib.DaggerLinear C` makes the fixed dagger conjugate-linear.
* `CatLib.TensorCategory.IsUnitaryFusion C`: a unitary fusion category.
* `CatLib.TensorCategory.IsUnitaryBraidedFusion C`: a unitary braided fusion category.
* `CatLib.TensorCategory.IsUnitaryModular C`: a unitary modular category, a unitary braided fusion
  category with trivial Müger centre.
-/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

open DaggerCategory

/-- A fusion category over `ℂ` with a dagger is a unitary fusion category when the dagger is
positive, the dagger of a tensor product of morphisms is the tensor product of their daggers,
and the associator and the two unitors are unitary: their daggers are their inverses.

Positive means, as in a C*-category, that `f† ∘ f`, for every morphism `f : X ⟶ Y`, is also
`g† ∘ g` for an endomorphism `g` of `X`, and that `f ∘ f† = 0` only for `f = 0`. The spaces of
morphisms are then finite-dimensional Hilbert spaces.

See more: reutter-uniqueness-unitary-structure p.6 ; lan-kong-wen-modular-extensions p.13
Convention: positivity is that of C*-categories (Reutter p. 6; test `isUnitaryFusion_iff_isCStarTensorCategory`). Lan, Kong and Wen p. 13 print only the half that f ∘ f† = 0 forces f = 0, and say that the spaces of morphisms are Hilbert spaces, which needs the other half too, f† ∘ f = g† ∘ g. -/
class IsUnitaryFusion (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] :
    Prop extends PositiveDagger C, UnitaryMonoidalCategory C

/-- The positive dagger and its monoidal laws determine algebraic unitarity
independently of the choice of C*-norm. -/
theorem IsUnitaryFusion.ofExisting (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C]
    [PositiveDagger C] [UnitaryMonoidalCategory C] : IsUnitaryFusion C where

/-- A braided fusion category over `ℂ` with a dagger is a unitary braided fusion category
when it is a unitary fusion category, so that its dagger is positive and its spaces of morphisms
are Hilbert spaces, and every braiding isomorphism is unitary: its dagger is its inverse.

See more: lan-kong-wen-modular-extensions p.13 ; reutter-uniqueness-unitary-structure p.6
Convention: the unitary fusion category is that of Reutter p. 6, with the positivity of C*-categories, so that the spaces of morphisms are Hilbert spaces as on p. 13; see `IsUnitaryFusion`. -/
class IsUnitaryBraidedFusion (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] : Prop
    extends IsUnitaryFusion C where
  dagger_braiding (X Y : C) : dagger (β_ X Y).hom = (β_ X Y).inv

/-- A braided fusion category over `ℂ` with a dagger is a unitary modular category when it is
a unitary braided fusion category and is non-degenerate: its Müger centre is trivial, every
transparent object being a direct sum of copies of the unit object.

See more: lan-kong-wen-modular-extensions p.14 ; reutter-uniqueness-unitary-structure p.6
Convention: the unitary fusion category beneath is that of Reutter p. 6, with the positivity of C*-categories; see `IsUnitaryFusion`. -/
class IsUnitaryModular (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] : Prop
    extends IsUnitaryBraidedFusion C where
  hasTrivialMugerCenter : HasTrivialMugerCenter C

end CatLib.TensorCategory

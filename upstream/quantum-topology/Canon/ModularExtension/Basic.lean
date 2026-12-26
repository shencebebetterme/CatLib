/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.TensorCat.Centralizer.Subcategory
public import Canon.TensorCat.Functor
public import Canon.TensorCat.Pivotal
public import Canon.TensorCat.Simples
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Tactic.Module

@[expose] public section
/-! # Super-modular categories and their minimal modular extensions -/

universe v v₁ v₂ u u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided monoidal functor `ι : B ⥤ M` is a **minimal non-degenerate extension** of the
braided category `B`, for short a minimal extension, when `M` is a non-degenerate braided fusion
category over `ℂ`, that is, a fusion category with trivial Müger centre, when `ι` is a
`ℂ`-linear braided full embedding, and when the objects of `M` that centralize the image of
the Müger centre `Z₂(B)` are exactly those isomorphic to the image of an object of `B`.

This is the notion that is left of a modular extension when unitarity is dropped from both
categories: neither a dagger nor a twist or spherical structure is asked of `B` or of `M`.  The
unitary notion, with a unitary modular category as target, is `TensorCat.ModularExtension`.
For a slightly degenerate `B` the Müger centre is super vector spaces, and the centralizer of
`B` in `M` is then the image of super vector spaces.

Convention: the braided fusion case of Definition 2.3, not the super-modular one; so, as in Remark 4.2 on unitarity, `B` and `M` carry no dagger, twist or spherical structure. Over `ℂ`, for any `B`, with `E = Z₂(B)`: the condition `E′|M = B` is equivalent to `B′|M = E` for fusion `B`.

See more: jones-morrison-nikshych-rowell-g-crossed p.2
See more: lan-kong-wen-modular-extensions p.14 -/
structure IsMinimalExtension {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] (ι : B ⥤ M) [ι.Braided] : Prop where
  isFusion : IsFusion ℂ M
  hasTrivialMugerCenter : HasTrivialMugerCenter M
  additive : ι.Additive
  linear : ι.Linear ℂ
  full : ι.Full
  faithful : ι.Faithful
  centralizer_map_mugerCenter : centralizer ((mugerCenter B).map ι) = ι.essImage

end TensorCat

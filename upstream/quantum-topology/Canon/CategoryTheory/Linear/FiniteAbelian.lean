/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.FullyDualizable
public import Canon.CategoryTheory.Linear.Semisimple
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.FieldTheory.Separable

@[expose] public section
universe v u u'

namespace CategoryTheory

open Limits

structure IsFiniteLengthObject {C : Type u} [Category.{v} C] (X : C) : Prop where
  isArtinianObject : IsArtinianObject X
  isNoetherianObject : IsNoetherianObject X

class IsFiniteAbelian (k : Type u') [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop where
  finiteDimensional_hom (X Y : C) : FiniteDimensional k (X ⟶ Y)
  isFiniteLengthObject (X : C) : IsFiniteLengthObject X
  enoughProjectives : EnoughProjectives C
  exists_finset_simple : ∃ S : Finset C, ∀ X : C, Simple X → ∃ Y ∈ S, Nonempty (X ≅ Y)

end CategoryTheory

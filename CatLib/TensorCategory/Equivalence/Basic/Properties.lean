/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Equivalence.Basic.
-/
module
/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Biproducts.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
/-
Finite length and semisimplicity are invariant under equivalences of categories.
-/
public import CatLib.TensorCategory.Equivalence.Basic

@[expose] public section
open CatLib
/-! # Equivalences of categories preserve finite length and semisimplicity -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- Equivalent categories are semisimple together. -/
theorem isSemisimple_congr (e : C ≌ D) : HasSimpleBiproducts C ↔ HasSimpleBiproducts D :=
  ⟨fun _ => HasSimpleBiproducts.of_isEquivalence e.functor,
    fun _ => HasSimpleBiproducts.of_isEquivalence e.inverse⟩

end CatLib.TensorCategory

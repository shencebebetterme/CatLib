/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 16:54:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod

/-! # Faithfulness of the underlying object functor on internal bimodules

A bimodule morphism is determined by its underlying arrow. This is the
faithfulness argument shared by Ce Shen’s grading and exactness proofs.
-/

@[expose] public section
namespace CategoryTheory.Bimod

theorem forget_faithful {E : Type*} [Category* E] [MonoidalCategory E]
    (A B : Mon E) : (Bimod.forget A (B := B)).Faithful :=
  ⟨fun {_X _Y f g} h => Bimod.hom_ext f g h⟩

end CategoryTheory.Bimod

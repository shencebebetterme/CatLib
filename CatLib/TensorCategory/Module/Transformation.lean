/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:41:04 +08:00
-/
module
/-
Module natural transformations between module functors.
-/
public import CatLib.TensorCategory.Module.Basic

/-! # Module transformations and inverse lineators

The square of DSPS, p. 40, uses the oplax lineator. The bundled module
functor category uses the lax lineator. They specify the same morphisms.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction

theorem IsModuleNatTrans.iff_oplax (C : Type*) [Category* C] [MonoidalCategory C]
    {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C] (a : F ⟶ G) :
    IsModuleNatTrans C a ↔
      ∀ (X : C) (m : M), δₗ F X m ≫ X ⊴ₗ a.app m = a.app (X ⊙ₗ m) ≫ δₗ G X m := by
  symm
  constructor
  · intro h X m
    rw [← cancel_mono (δₗ G X m),Category.assoc,← h X m,μₗ_comp_δₗ_assoc,
      Category.assoc,μₗ_comp_δₗ,Category.comp_id]
  · intro h X m
    rw [← cancel_mono (μₗ G X m),Category.assoc,← h X m,δₗ_comp_μₗ_assoc,
      Category.assoc,δₗ_comp_μₗ,Category.comp_id]

end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:07:07 +08:00
-/
module

public import CatLib.TensorCategory.Center.PicardBimoduleFunctor

/-! # The left module underlying the regular Picard comparison

A bimodule comparison from the positive regular module to the ordinary
regular bimodule can be normalized by precomposing with the positive lift
of its inverse left module equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v

variable (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type (max u v)) [Category.{v} C] [FiniteTensorCategory k C] [BraidedCategory C]

local notation "E" => regular k C
local notation "R" => MoritaModule.regular k C

/-- The regular Picard module admits a comparison with the regular
bimodule whose underlying left module functor is the identity up to
module natural isomorphism. -/
theorem regular_identity_bimodule :
    ∃ J : BimoduleCategoryEquivalence C C (E).morita.carrier (R).carrier,
      Nonempty (J.functor.toModuleFunctor ≅ ModuleFunctor.id C C) := by
  obtain ⟨J⟩ := regular_bimodule k C
  let e : ModuleEquivalence C (E).carrier (E).carrier :=
    { toModuleFunctor := J.inverse.toModuleFunctor
      isEquivalence := J.toEquivalence.isEquivalence_inverse }
  refine ⟨((E).bimoduleEquivalence (E) e).trans J, ⟨?_⟩⟩
  exact ModuleFunctor.isoMk (BimoduleFunctor.forget.mapIso J.counitIso)
    J.counitIso.hom.left J.counitIso.inv.left

end CatLib.PicardModule

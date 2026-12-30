/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:08:36 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModuleEquivalences
public import CatLib.FusionCategory.Unitarity.ReverseTensor
public import CatLib.TensorCategory.Module.BimoduleInverse
public import CatLib.TensorCategory.Module.BimoduleTransport

/-! # Right unitary replacement of a bimodule equivalence

A right-module natural isomorphism transports the left lineator with
its interchange. No dagger on the category acting on the left is required.
-/

@[expose] public section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Functor.LeftLinear CatLib.Unitary
attribute [local instance] monoidalOppositeLeftAction UnitaryFusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory C] [UFC D]
    [Abelian M] [Linear ℂ M] [CStarCategory M] [FiniteAbelianCategory ℂ M]
    [Abelian N] [Linear ℂ N] [CStarCategory N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalRightAction D M]
    [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]
    [LinearModuleCategory Dᴹᵒᵖ M ℂ] [LinearModuleCategory Dᴹᵒᵖ N ℂ]
    [Modules.DaggerAction Dᴹᵒᵖ M] [Modules.DaggerAction Dᴹᵒᵖ N]

/-- Unitarize the right lineator while preserving the full bimodule isomorphism class. -/
theorem exists_unitary_right (sM : ∀ m : M, IsFiniteSemisimple m)
    (sN : ∀ n : N, IsFiniteSemisimple n) (H : BimoduleFunctor C D M N)
    [H.toFunctor.IsEquivalence] :
    ∃ G : BimoduleFunctor C D M N, Nonempty (G ≅ H) ∧ G.toFunctor.IsEquivalence ∧
      PreservesDagger G.toFunctor ∧
      ∀ (Y : Dᴹᵒᵖ) (m : M), IsUnitaryIso (μₗIso G.toFunctor Y m) := by
  obtain ⟨G,⟨i⟩,p,u⟩ := Modules.equivalence sM sN H.rightEquivalence
  let a : G.toModuleFunctor ≅ H.asRight := i.symm
  exact ⟨H.overRight a, ⟨H.overRightIso a⟩, G.isEquivalence, p, u⟩

end CatLib.BimoduleFunctor

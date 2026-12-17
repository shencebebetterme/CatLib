/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.TensorCategory.Module.ExactActionProjectives

/-! # Adjoints of module functors (§7.11.4) -/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory Limits

variable (k : Type*) [Field k] {C M N : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [EnoughProjectives C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]

/-- EGNO 7.11.4, with the finite module categories specified in the errata.
The functor is exact by §7.6.9, hence admits adjoints on both sides. -/
theorem moduleFunctor_hasAdjoints [FiniteAbelianCategory k M]
    (exactM : IsExactModuleAction C M) (F : ModuleFunctor C M N) [F.toFunctor.Additive] [F.toFunctor.Linear k] :
    F.toFunctor.IsRightAdjoint ∧ F.toFunctor.IsLeftAdjoint := by
  let exact := (Functor.exact_tfae F.toFunctor).out 1 4 |>.1
    (additive_moduleFunctor_exact k exactM F.toFunctor)
  let := exact.1
  let := exact.2
  exact ⟨FiniteLeftAdjoint.isRightAdjoint k F.toFunctor, FiniteRightAdjoint.isLeftAdjoint k F.toFunctor⟩

end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:20:58 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModuleDual
public import CatLib.FusionCategory.Unitarity.ModulePresentation
public import CatLib.TensorCategory.Module.MoritaTransport

/-! # Unitary functor categories computed on presentations

Change either module category by a linear module equivalence. The
comparison on right exact functors is linear and preserves composition.
Neither the original source nor the original target needs a dagger.
-/

@[expose] public section
noncomputable section

namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

variable {C M N P Q : Type*} [Category* C] [Category* M] [Category* N] [Category* P] [Category* Q]
  [UFC C]
  [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
  [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N] [LinearModuleCategory C N ℂ]
  [Abelian P] [Linear ℂ P] [MonoidalLeftAction C P] [LinearModuleCategory C P ℂ]
  [Abelian Q] [Linear ℂ Q] [MonoidalLeftAction C Q] [LinearModuleCategory C Q ℂ]
  [CStarCategory M] [DaggerAction C M] [FiniteAbelianCategory ℂ M]
  [CStarCategory N] [DaggerAction C N] [FiniteAbelianCategory ℂ N]
  (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
  (S : ModuleEquivalence C M P) (T : ModuleEquivalence C N Q)

local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C M N)

/-- Change presentations after forgetting the dagger. The equivalence
applies to arbitrary pairs of finite semisimple unitary actions. -/
def rightExactComparison : U ≌ RightExactModuleFunctor C P Q ℂ :=
  (rightExactEquivalence C sM sN).trans (ModuleFunctor.congrExact S T ℂ)

instance : (rightExactComparison sM sN S T).functor.Additive :=
  inferInstanceAs ((rightExactEquivalence C sM sN).functor ⋙
    (ModuleFunctor.congrExact S T ℂ).functor).Additive

instance : (rightExactComparison sM sN S T).functor.Linear ℂ :=
  inferInstanceAs (((rightExactEquivalence C sM sN).functor ⋙
    (ModuleFunctor.congrExact S T ℂ).functor).Linear ℂ)

instance : (rightExactComparison sM sM S S).functor.Monoidal :=
  inferInstanceAs ((rightExactEquivalence C sM sM).functor ⋙
    (ModuleFunctor.congrExact S S ℂ).functor).Monoidal

end CatLib.Unitary.Modules

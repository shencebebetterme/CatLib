/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:15:12 +08:00
-/
import CatLib.TwoCategory.Suspension.ModDirectSums

/-! # Products and direct sums of module categories -/

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open Functor.LaxLeftLinear

variable {C T M N : Type*} [Category* C] [Category* T] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C T] [MonoidalLeftAction C M]
    [MonoidalLeftAction C N]

open scoped ModuleDirectSum

noncomputable example : ModuleFunctor C T M × ModuleFunctor C T N ≌
    ModuleFunctor C T (M × N) :=
  ModuleDirectSum.pairingEquivalence C T M N

example (F : ModuleFunctor C T M) (G : ModuleFunctor C T N) (c : C) (t : T) :
    let E := ModuleDirectSum.pairingEquivalence C T M N
    μₗ (E.functor.obj (F,G)).toFunctor c t =
      (μₗ F.toFunctor c t, μₗ G.toFunctor c t) := rfl

noncomputable example (F : ModuleFunctor C T (M × N)) :
    ModuleDirectSum.pair (F.comp (ModuleDirectSum.fst C M N))
      (F.comp (ModuleDirectSum.snd C M N)) ≅ F :=
  ModuleDirectSum.pairProjections C T M N F

#print axioms ModuleDirectSum.pairingEquivalence
#print axioms ModuleDirectSum.pairProjections
#print axioms ModuleDirectSum.rightAction
#print axioms SemisimpleModuleCat.zeroModuleFunctor
#print axioms SemisimpleModuleCat.binaryDirectSum
#print axioms SemisimpleModuleCat.hasFiniteSums

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:50:20 +08:00
-/
import CatLib.TensorCategory.Module.DualCenterConjugation
import CatLib.TensorCategory.Module.MoritaHomCenter
import CatLib.TensorCategory.Module.RestrictionCenter
import CatLib.TensorCategory.Module.DoubleCenterTransport
import CatLib.TensorCategory.Center.SimpleModuleCenter

open CatLib CategoryTheory MonoidalCategory MonoidalOpposite

noncomputable example {k : Type*} [Field k] {C M : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (h : IsFaithfulModuleCategory C M) :
    LinearBraidedEquivalence k (Center C) (Center (DualModuleCategory C M k)ᴹᵒᵖ) :=
  CentralEnd.moduleCenterEquivalence k h

#print axioms ModuleFunctor.conjugate_centerAction
#print axioms DualModuleCategory.moritaHom_center
#print axioms RestrictAction.centerAction_compare
#print axioms DualModuleCategory.doubleCenter_transport
#print axioms CentralEnd.moduleCenterEquivalence

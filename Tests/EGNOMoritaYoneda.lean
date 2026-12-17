/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:09:43 +08:00
-/
import CatLib.TensorCategory.Module.MoritaYoneda

/-! The comparison for (7.36) recovers the original module category,
including its action associator. -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open CatLib CatLib.DualModuleCategory
open scoped MonoidalLeftAction
attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian
universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    (exactN : IsExactModuleAction C N)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "R" => RightExactModuleFunctor C M N k
local notation "W" => RightExactModuleFunctor D Q R k
local notation "L" => moritaSecondDual k C M

include exactN in
example (X : C) (n : N) (H : Q) (m : M) :
    (((moritaYonedaLineator k M exactN X n).hom.hom.hom.app H).hom.hom.app m) =
      (αₗ (H.obj.toFunctor.obj m) X n).hom :=
  moritaYonedaLineator_app k M exactN X n H m

example (exactM : IsExactModuleAction C M) (faithful : IsFaithfulModuleCategory C M) :
    (moritaYoneda k M exactN).IsEquivalence :=
  moritaYoneda_isEquivalence k M exactM exactN faithful

include exactN in
example (exactM : IsExactModuleAction C M) (faithful : IsFaithfulModuleCategory C M) :
    letI := RestrictAction.action (L) W
    ModuleEquivalence C N W :=
  moritaYonedaEquivalence k M exactM exactN faithful

#print axioms orbitComparison
#print axioms orbitComposition
#print axioms orbitComposition_app
#print axioms moritaYoneda
#print axioms moritaYoneda_isEquivalence
#print axioms moritaYonedaLineator_app
#print axioms moritaYoneda_linear
#print axioms moritaYonedaEquivalence

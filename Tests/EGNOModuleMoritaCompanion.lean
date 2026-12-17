/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:11:32 +08:00
-/
import CatLib.TensorCategory.Module.MoritaCompanion

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction CatLib
open CatLib.DualModuleCategory

#check moritaRegularTarget
#check moritaRegularTargetExact
#check moritaCompanion
#check moritaCompanion_obj
#check moritaCompanion_μₗ_app
#check moritaCompanionEquivalence
#print axioms moritaRegularTarget
#print axioms moritaRegularTarget_linear
#print axioms moritaRegularTargetExact
#print axioms moritaCompanion
#print axioms moritaCompanion_obj
#print axioms moritaCompanion_isEquivalence
#print axioms moritaCompanion_mapLinear
#print axioms moritaCompanion_linear
#print axioms moritaCompanion_μₗ_app
#print axioms moritaCompanionEquivalence

attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "W" => RightExactModuleFunctor D Q D k

example (h : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M) :
    letI := reverseFiniteMultitensorOfExact k h
    letI := RestrictAction.action (moritaSecondDual k C M) W
    Nonempty (ModuleEquivalence C M W) :=
  ⟨moritaCompanionEquivalence k h hf⟩

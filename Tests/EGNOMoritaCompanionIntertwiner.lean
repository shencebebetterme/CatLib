/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:13:38 +08:00
-/
import CatLib.TensorCategory.Module.MoritaCompanionIntertwiner

open CatLib CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction

#check rankOneLineatorIso
#check moritaCompanionModule
#check moritaCompanionApp
#check moritaCompanionIso
#check moritaCompanionIntertwiner

attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] (exactM : IsExactModuleAction C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "W" => RightExactModuleFunctor D Q D k
local notation "A" => moritaSecondDual k C M

example (a : D) (m : M) (H : Q) (x : M) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
    letI := (regularMoritaImage k exactM).1
    letI := (regularMoritaImage k exactM).2.1
    letI := regularLinearModuleCategory (C := D) k
    letI := RestrictAction.action (A) W
    ((((moritaCompanionIntertwiner k exactM).iso a).hom.hom.app m).hom.hom.app H).unmop.unmop.hom.hom.app x = μₗ a.unmop.unmop.obj.toFunctor (H.obj.toFunctor.obj x) m := rfl

#print axioms CatLib.DualModuleCategory.rankOneLineatorIso
#print axioms CatLib.DualModuleCategory.moritaCompanionApp
#print axioms CatLib.DualModuleCategory.moritaCompanionIso
#print axioms CatLib.DualModuleCategory.moritaCompanionIntertwiner

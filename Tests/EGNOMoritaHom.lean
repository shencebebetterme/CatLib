/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:06:18 +08:00
-/
import CatLib.TensorCategory.Module.MoritaEquivalence

noncomputable section
open CatLib CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite

#check precompositionAction
#check actionRight_precomposition
#check actionLeft_precomposition
#check precompositionLinearModuleCategory
#check precompositionExact
#check moritaImage
#check moritaHom
#check exists_faithful_module_functor
#check precompose_cover
#check moritaHomFullyFaithful
#check moritaHomComparison
#check moritaHom_essSurj
#check moritaHom_isEquivalence
#check moritaHomEquivalence

universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

variable (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (exactP : IsExactModuleAction C P) (faithful : IsFaithfulModuleCategory C M)

example :
    letI := RightExactModuleFunctor.abelian k C M N
    letI := RightExactModuleFunctor.abelian k C M P
    RightExactModuleFunctor C N P k ≌ RightExactModuleFunctor D X Y k :=
  moritaHomEquivalence k M exactM exactN exactP faithful

example (F : RightExactModuleFunctor C N P k) (H : X) :
    ((moritaHomEquivalence k M exactM exactN exactP faithful).functor.obj F).obj.toFunctor.obj H =
      (RightExactModuleFunctor.postcompose M F).obj H := rfl

#print axioms CatLib.DualModuleCategory.precompositionAction
#print axioms CatLib.DualModuleCategory.precompositionLinearModuleCategory
#print axioms CatLib.DualModuleCategory.precompositionExact
#print axioms CatLib.DualModuleCategory.moritaImage
#print axioms CatLib.DualModuleCategory.moritaHom
#print axioms CatLib.DualModuleCategory.exists_faithful_module_functor
#print axioms CatLib.DualModuleCategory.moritaHomFullyFaithful
#print axioms CatLib.DualModuleCategory.moritaHomComparison
#print axioms CatLib.DualModuleCategory.moritaHom_essSurj
#print axioms CatLib.DualModuleCategory.moritaHomEquivalence

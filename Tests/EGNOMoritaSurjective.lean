/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:04:36 +08:00
-/
import CatLib.TensorCategory.Module.MoritaSurjective

/-! EGNO 7.12.16, finite exact module categories without semisimplicity. -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open CatLib CatLib.DualModuleCategory

universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]

attribute [local instance] RightExactModuleFunctor.abelian

variable (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (exactP : IsExactModuleAction C P)

example : (moritaHom k M exactN exactP).Additive := inferInstance
example : (moritaHom k M exactN exactP).Linear k := inferInstance

include exactM in
example {U V : RightExactModuleFunctor C N P k} (f : U ⟶ V) :
    PreservesColimit (parallelPair f 0) (moritaHom k M exactN exactP) :=
  moritaHom_preservesCokernel k M exactM exactN exactP f

include exactM in
example (faithful : IsFaithfulModuleCategory C M) :
    (moritaHom k M exactN exactP).EssSurj :=
  moritaHom_essSurj k M exactM exactN exactP faithful

#print axioms RightExactModuleFunctor.preservesCokernels_of_evaluation
#print axioms moritaHom_additive
#print axioms moritaHom_linear
#print axioms moritaHomUnitIso
#print axioms moritaHom_preservesCokernel
#print axioms moritaComposite_preservesCokernel
#print axioms moritaHom_essSurj

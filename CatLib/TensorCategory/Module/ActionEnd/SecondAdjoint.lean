/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:28:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.LeftExactness
public import CatLib.TensorCategory.Module.DualRigidity

/-! # Exactness of the second right adjoint of the module action -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable (k : Type v) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [IsAlgClosed k]
    (ex : IsExactModuleAction C M)
local notation "R" => RightExactLinearFunctor k M M
local notation "A" => action k C M
local notation "U" => right k C M

instance right_additive : (U).Additive := (adj k C M).right_adjoint_additive
instance right_linear : (U).Linear k := ModuleAdjunction.rightAdjoint_kLinear k (adj k C M)

include ex in
theorem right_colimits : PreservesFiniteColimits U := by
  let := ProjectiveEvaluation.abelian k M M
  obtain ⟨_,_⟩ := ActionEnd.exact k C M ex (adj k C M)
  let := Functor.preservesHomology_of_preservesEpis_and_kernels U
  exact Functor.preservesFiniteColimits_of_preservesHomology U

include ex in
theorem right_hasAdjoint : (U).IsLeftAdjoint := by
  let := ProjectiveEvaluation.abelian k M M
  let := ProjectiveEvaluation.finiteAbelian k M M
  let := right_colimits k C M ex
  exact FiniteRightAdjoint.isLeftAdjoint k U

def second : C ⥤ R :=
  let := right_hasAdjoint k C M ex
  (U).rightAdjoint

def secondAdj : U ⊣ second k C M ex :=
  let := right_hasAdjoint k C M ex
  Adjunction.ofIsLeftAdjoint U

local notation "V" => second k C M ex
instance second_additive : (V).Additive := (secondAdj k C M ex).right_adjoint_additive
instance second_linear : (V).Linear k := ModuleAdjunction.rightAdjoint_kLinear k (secondAdj k C M ex)

omit [IsAlgClosed k] in
include ex in
theorem right_projectives : (U).PreservesProjectiveObjects := by
  let := (adj k C M).isLeftAdjoint
  let := action_preserves_limits k C M
  let := ProjectiveEvaluation.abelian k M M
  let : (A).PreservesMonomorphisms := inferInstance
  let := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (adj k C M)
  refine ⟨fun {F} hp => ?_⟩
  let := (endofunctor_frobenius k ex F).mp hp
  exact FiniteAbelianCategory.projective_of_injective k
    (fun (X : C) _ => injective_of_projective X) ((U).obj F)

theorem second_exact : PreservesFiniteLimits V ∧ PreservesFiniteColimits V := by
  let := ProjectiveEvaluation.abelian k M M
  let := ProjectiveEvaluation.finiteAbelian k M M
  let := (secondAdj k C M ex).isRightAdjoint
  let := right_projectives k C M ex
  let := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects (secondAdj k C M ex)
  let := Functor.preservesHomology_of_preservesEpis_and_kernels V
  exact ⟨inferInstance,Functor.preservesFiniteColimits_of_preservesHomology V⟩

end CatLib.ActionEnd

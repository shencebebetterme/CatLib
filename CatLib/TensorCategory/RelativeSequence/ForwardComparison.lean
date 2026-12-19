/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:55:09 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.FunctorCriterion
public import CatLib.TensorCategory.Module.BalancedVectorAdjoint
public import CatLib.TensorCategory.Module.RelativeVectorDual
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Forward comparison by right extension of scalar kernels -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type v} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,v+1} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)
open BalancedBifunctor FiniteVectorDual

set_option backward.isDefEq.respectTransparency false

/-- Forward comparison in scalar kernels. Right extend the balanced
kernel of G along the action and interpret it as a functor M → C. -/
def forward :
    letI := RestrictAction.action i B
    RightExactModuleFunctor A M B k ⥤ RightExactLinearFunctor k M C := by
  letI := RestrictAction.action i B
  letI := RestrictAction.right i B
  exact (moduleEquivalence k M i).functor ⋙
    (vectorRestriction (pairing i T lin)).rightAdjoint ⋙ (deligneEquivalence k T).inverse

/-- Duality exchanges pullback of scalar kernels with forward comparison. -/
def forwardAdjunction :
    letI := RestrictAction.action i B
    pullback i T lin ⊣ forward i T lin := by
  letI := RestrictAction.action i B
  letI := RestrictAction.right i B
  exact (deligneEquivalence k T).toAdjunction.comp
    ((Adjunction.ofIsLeftAdjoint (vectorRestriction (pairing i T lin))).comp
      (moduleEquivalence k M i).symm.toAdjunction)

/-- Theorem 3.6 with the forward comparison in its scalar kernel
presentation. It exists even if the action pairing is not dominant. -/
theorem exact_iff_forward [i.Full] (e : Extends i T) (ex : IsExactModuleAction A M)
    (ind : IsIndecomposableModuleCategory k A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := RestrictAction.action i B
    IsExact i T ↔ (forward i T lin).IsEquivalence := by
  let := RestrictAction.action i B
  rw [exact_iff_pullback i T lin e ex ind nz]
  have h := forwardAdjunction i T lin
  exact ⟨fun _ => h.isEquivalence_right_of_isEquivalence_left,
    fun _ => h.isEquivalence_left_of_isEquivalence_right⟩

end RelativeSequence
end CatLib

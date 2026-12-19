/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:48:52 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.VectorCriterion
public import CatLib.TensorCategory.Module.BalancedScalarKernel

/-! # The functor category test for relative exactness -/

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

/-- Pull back scalar kernels along (b,m) ↦ b ⊙ J(m). -/
def pullback :
    letI := RestrictAction.action i B
    RightExactLinearFunctor k M C ⥤ RightExactModuleFunctor A M B k := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i B
  exact (deligneEquivalence k T).functor ⋙ vectorRestriction (pairing i T lin) ⋙
    (moduleEquivalence k M i).inverse

/-- The comparison of balanced kernels is natural in the functor M → C. -/
def pullbackIso :
    letI := RestrictAction.right i B
    letI := RestrictAction.action i B
    pullback i T lin ⋙ (moduleEquivalence k M i).functor ≅
      (deligneEquivalence k T).functor ⋙ vectorRestriction (pairing i T lin) := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i B
  exact Functor.isoWhiskerLeft
    ((deligneEquivalence k T).functor ⋙ vectorRestriction (pairing i T lin))
    (moduleEquivalence k M i).counitIso

/-- The two functor categories in Theorem 3.6(iii), tested by pullback
in the reverse direction. No model for the relative product is needed. -/
theorem exact_iff_pullback [i.Full] (e : Extends i T) (ex : IsExactModuleAction A M)
    (ind : IsIndecomposableModuleCategory k A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := RestrictAction.action i B
    IsExact i T ↔ (pullback i T lin).IsEquivalence := by
  let := RestrictAction.right i B
  let := RestrictAction.action i B
  rw [exact_iff_vector i T lin e ex ind nz]
  constructor
  · intro test
    let : (vectorRestriction (pairing i T lin)).IsEquivalence := test
    unfold pullback
    infer_instance
  · intro h
    have h' := Functor.isEquivalence_of_iso (pullbackIso i T lin)
    exact Functor.isEquivalence_of_comp_left (deligneEquivalence k T).functor
      (vectorRestriction (pairing i T lin))

end RelativeSequence
end CatLib

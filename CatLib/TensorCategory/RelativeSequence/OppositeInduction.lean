/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:58:21 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ForwardComparison
public import CatLib.TensorCategory.Module.BalancedProbeComparison
public import CatLib.CategoryTheory.AdjointComparison

/-! # The comparison on functor categories as opposite induction -/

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

/-- The dual of C ⊠ M presented by ordinary functors. -/
def ordinaryModel : Nᵒᵖ ≌ RightExactLinearFunctor k M C :=
  (dualYoneda k N).asEquivalence.trans (deligneEquivalence k T).symm

variable {P : Type*} [Category.{v} P] [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    (S : letI := RestrictAction.right i B; RightExactBalancedFunctor A B M P k)
    (univ : letI := RestrictAction.right i B
      (relativeDeligneRestriction (ModuleCat.{v} k) k S).IsEquivalence)

/-- The dual of B ⊠ₐ M presented by A-module functors. -/
def moduleModel :
    letI := RestrictAction.action i B
    Pᵒᵖ ≌ RightExactModuleFunctor A M B k := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i B
  let : (relativeDeligneRestriction (ModuleCat.{v} k) k S).IsEquivalence := univ
  let : (vectorRestriction S).IsEquivalence := vectorRestriction.finite_equivalence S
  exact (dualYoneda k P).asEquivalence.trans
    ((vectorRestriction S).asEquivalence.trans (moduleEquivalence k M i).symm)

/-- Under the dual presentations the forward functor is the opposite of
the induction comparison L. The comparison on pure tensors only needs
to be given as a balanced natural isomorphism. -/
def forwardIso (L : RightExactLinearFunctor k P N)
    (e : letI := RestrictAction.right i B
      S.obj.postcompose L.obj ≅ (pairing i T lin).obj) :
    letI := RestrictAction.action i B
    forward i T lin ≅
      (moduleModel i S univ).inverse ⋙ L.obj.op ⋙ (ordinaryModel (B := B) T).functor := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i B
  let : L.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ L.property.1
  let : L.obj.Linear k := L.property.2
  let : PreservesFiniteColimits L.obj := L.property.1
  let : L.obj.IsLeftAdjoint := FiniteRightAdjoint.isLeftAdjoint k L.obj
  let a := Adjunction.ofIsLeftAdjoint L.obj
  let D := deligneEquivalence k T
  let H := moduleEquivalence k M i
  let U := vectorRestriction (pairing i T lin)
  let h : (ordinaryModel (B := B) T).functor ⋙ pullback i T lin ≅
      L.obj.rightAdjoint.op ⋙ (moduleModel i S univ).functor :=
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (dualYoneda k N) D.counitIso) U ≪≫
        vectorRestriction.comparison S (pairing i T lin) a e) H.inverse
  exact conjugateRightAdjoint (ordinaryModel (B := B) T) (moduleModel i S univ) a.op
    (forwardAdjunction i T lin) h

end RelativeSequence
end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:59:33 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.OppositeInduction

/-! # The two comparisons for a chosen finite relative product -/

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
variable {k : Type v} [Field k] [IsAlgClosed k] {A B C M : Type*} {N : Type (v+1)}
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

variable {P : Type*} [Category.{v} P] [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    (S : letI := RestrictAction.right i B
      RelativeDeligneTensorProduct.{v,v+1} (C := A) (M := B) (N := M) (P := P) k)

/-- The forward comparison on functor categories is induced by the
opposite of Φ∗, the extension of the paired action from B × M. -/
def forwardInduction :
    letI := RestrictAction.right i B
    letI := RestrictAction.action i B
    forward i T lin ≅
      (moduleModel i S.tensor (S.universal (ModuleCat.{v} k))).inverse ⋙
      (S.lift (pairing i T lin)).obj.op ⋙ (ordinaryModel (B := B) T).functor := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i B
  exact forwardIso i T lin S.tensor (S.universal (ModuleCat.{v} k))
    (S.lift (pairing i T lin)) (S.liftIso (pairing i T lin))

include S in
/-- Test exactness on the actual functor out of any chosen product,
without assuming dominance. -/
theorem exact_iff_induction [i.Full] (e : Extends i T) (ex : IsExactModuleAction A M)
    (ind : IsIndecomposableModuleCategory k A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := RestrictAction.right i B
    IsExact i T ↔ (S.lift (pairing i T lin)).obj.IsEquivalence := by
  let := RestrictAction.right i B
  let := RestrictAction.action i B
  let H := moduleModel i S.tensor (S.universal (ModuleCat.{v} k))
  let K := ordinaryModel (B := B) T
  let L := (S.lift (pairing i T lin)).obj
  rw [exact_iff_forward i T lin e ex ind nz,
    Functor.isEquivalence_iff_of_iso (forwardInduction i T lin S)]
  change (H.inverse ⋙ L.op ⋙ K.functor).IsEquivalence ↔ L.IsEquivalence
  constructor
  · intro h
    have := Functor.isEquivalence_of_comp_left H.inverse (L.op ⋙ K.functor)
    have := Functor.isEquivalence_of_comp_right L.op K.functor
    exact L.op.asEquivalence.unop.isEquivalence_functor
  · intro h
    infer_instance

end RelativeSequence
end CatLib

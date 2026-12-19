/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:21:36 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualTranslations
public import CatLib.TensorCategory.Module.LineatorTransport

/-! # Transport of the dual slice to the Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
/-- Transfer the module comparison on the mixed slice back through
the equivalence implementing dual restriction. -/
@[instance_reducible] def transportSlice {D E U R L : Type*} [Category* D] [Category* E] [Category* U]
    [Category* R] [Category* L] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction E U] [MonoidalLeftAction E R] [MonoidalLeftAction D L]
    (e : U ≌ R) [e.functor.LeftLinear E] (j : D ⥤ E) [j.Monoidal]
    (J : L ⥤ U) (H : L ⥤ R) (t : J ⋙ e.functor ≅ H)
    (h : letI := RestrictAction.action j R; H.LeftLinear D) :
    letI := RestrictAction.action j U
    J.LeftLinear D := by
  let := RestrictAction.action j U
  let := RestrictAction.action j R
  let K : ModuleFunctor E U R := ⟨e.functor⟩
  let f : ModuleEquivalence D U R := {
    toModuleFunctor := RestrictAction.restrict j K
    isEquivalence := inferInstanceAs e.functor.IsEquivalence }
  let V : ModuleFunctor D L R := { toFunctor := H, linear := h }
  let G := V.comp f.inverse.toModuleFunctor
  let u : G.toFunctor ≅ J :=
    Functor.isoWhiskerRight t.symm e.functor.asEquivalence.inverse ≪≫
    Functor.associator J e.functor e.functor.asEquivalence.inverse ≪≫
    Functor.isoWhiskerLeft J e.functor.asEquivalence.unitIso.symm ≪≫ J.rightUnitor
  exact ModuleFunctor.transportLinear D u

variable {k : Type l} [Field k] {A B M W : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {E : Type*} [Category.{v} E] [FiniteTensorCategory k E]
    (d : DualModel k B W E)
    {L Q U : Type*} [Category.{v} L] [Category.{v} Q] [Category.{v} U]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (V : DeligneTensorProduct.{v,max (v+1) l} k L M W)
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)
    (a : DualModel k A M Q)

local notation "R" => RightExactModuleFunctor A M W k


variable {D : Type*} [Category.{v} D] [FiniteTensorCategory k D]
    [MonoidalLeftAction D L] (j : D ⥤ E) [j.Monoidal]

include a in
theorem dual_slice_joint (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W)
    (h : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V)
    (r : letI := RestrictAction.action i W
         letI := d.monoidal
         letI := RestrictAction.action (d.equiv.functor ⋙ dualTensorFunctor k i W) R
         letI := RestrictAction.action j R
         h.inclusion.LeftLinear D) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧ JointTranslations E S ∧
        Nonempty (letI := RestrictAction.action j U; (slice S).LeftLinear D) := by
  let := RestrictAction.action i W
  let := d.monoidal
  let := RestrictAction.action (d.equiv.functor ⋙ dualTensorFunctor k i W) R
  obtain ⟨_,_,res,tr,_,e,⟨lin⟩,⟨t⟩⟩ := dualTranslations_joint i d V S a ex ew h
  exact ⟨inferInstance,inferInstance,res,tr,⟨transportSlice e j (slice S) h.inclusion t r⟩⟩

include a in
theorem dual_slice (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W)
    (h : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V)
    (r : letI := RestrictAction.action i W
         letI := d.monoidal
         letI := RestrictAction.action (d.equiv.functor ⋙ dualTensorFunctor k i W) R
         letI := RestrictAction.action j R
         h.inclusion.LeftLinear D) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧ Translations E S ∧
        Nonempty (letI := RestrictAction.action j U; (slice S).LeftLinear D) := by
  obtain ⟨act,lin,res,tr,w⟩ := dual_slice_joint i d V S a j ex ew h r
  exact ⟨act,lin,res,tr.weak S,w⟩

end CatLib.RelativeSequence

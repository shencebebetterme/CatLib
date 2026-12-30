/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:18:39 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ParityCharacter

/-! # Homogeneous matrix coefficients of a super fiber functor

The covector and vector may have different parity. The ordinary
coend product picks up a sign from each of the two crossings.
After the multiplication is modified only the total degrees remain.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open Tannaka Super
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u
variable {k : Type u} [Field k] [NeZero (2 : k)]
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [HasCoend (bifunctor F)]
    {X Y : C} (z : TensorAut F)
local notation "Q" => Coend F

def superEntry (i j : Bool) (φ : Dual k (F.obj X)) (x : F.obj X) : Q :=
  coeff F X (φ.comp (part z X i).hom) ((part z X j).hom x)

omit [Abelian C] in
theorem split_coeff (φ : Dual k (F.obj X)) (x : F.obj X) :
    coeff F X φ x =
      (superEntry z false false φ x + superEntry z false true φ x) +
      (superEntry z true false φ x + superEntry z true true φ x) := by
  have v : (part z X false).hom x + (part z X true).hom x = x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (slice_sum (z.asIso.hom.hom.app X))) x
  have w : φ.comp (part z X false).hom + φ.comp (part z X true).hom = φ := by
    rw [← LinearMap.comp_add]
    have e := congrArg ModuleCat.Hom.hom (slice_sum (z.asIso.hom.hom.app X))
    exact (congrArg (fun a => φ.comp a) e).trans (LinearMap.comp_id φ)
  change bilinear F X φ x =
    (bilinear F X (φ.comp (part z X false).hom) ((part z X false).hom x) +
      bilinear F X (φ.comp (part z X false).hom) ((part z X true).hom x)) +
    (bilinear F X (φ.comp (part z X true).hom) ((part z X false).hom x) +
      bilinear F X (φ.comp (part z X true).hom) ((part z X true).hom x))
  rw [← map_add,← map_add,v,← LinearMap.add_apply,← map_add,w]

variable [F.Additive]

@[elab_as_elim] theorem entry_induction {P : (Q) → Prop} (x : Q)
    (add : ∀ a b, P a → P b → P (a+b))
    (entry : ∀ (X : C) (i j : Bool) (φ : Dual k (F.obj X)) (v : F.obj X),
      P (superEntry z i j φ v)) : P x := by
  obtain ⟨X,φ,v,rfl⟩ := exists_coeff F x
  rw [split_coeff z]
  exact add _ _ (add _ _ (entry X _ _ φ v) (entry X _ _ φ v))
    (add _ _ (entry X _ _ φ v) (entry X _ _ φ v))

variable [Linear k C] [BraidedCategory C] {z : TensorAut F} (h : IsSuperFiberFunctor F z)
    [∀ X, FiniteDimensional k (F.obj X)] [RightRigidCategory C]
local notation "Z" => parityCharacter h.square

theorem entry_left (i j : Bool) (φ : Dual k (F.obj X)) (x : F.obj X) :
    HasDegree (Z).left.toLinearMap i (superEntry z i j φ x) := by
  rw [HasDegree,AlgHom.toLinearMap_apply,superEntry,left_coeff]
  have e := congrArg ModuleCat.Hom.hom (parity_slice (h.square_app X) i)
  change coeff F X (φ.comp ((z.asIso.hom.hom.app X ≫ part z X i).hom)) _ = _
  unfold part
  rw [e]
  cases i
  · rfl
  · change (bilinear F X).flip ((part z X j).hom x) (φ.comp (-(part z X true).hom)) =
      -((bilinear F X).flip ((part z X j).hom x) (φ.comp (part z X true).hom))
    rw [LinearMap.comp_neg,map_neg]

omit [NeZero (2 : k)] in
theorem entry_right (i j : Bool) (φ : Dual k (F.obj X)) (x : F.obj X) :
    HasDegree (Z).right.toLinearMap j (superEntry z i j φ x) := by
  rw [HasDegree,AlgHom.toLinearMap_apply,superEntry,right_coeff]
  have e : (z.asIso.hom.hom.app X).hom ((part z X j).hom x) = BoolSign.oriented j ((part z X j).hom x) :=
    by
      have v := proj_degree (p := (z.asIso.hom.hom.app X).hom)
        (fun a => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h.square_app X)) a) j x
      cases j <;> exact v
  rw [e]
  exact sign_map (bilinear F X (φ.comp (part z X i).hom)) j _

theorem entry_degree (i j : Bool) (φ : Dual k (F.obj X)) (x : F.obj X) :
    HasDegree (Z).parity.toLinearMap (i ^^ j) (superEntry z i j φ x) := by
  let a := superEntry z i j φ x
  have l : (Z).left.toLinearMap a = BoolSign.oriented i a := entry_left h _ _ _ _
  have r : (Z).right.toLinearMap a = BoolSign.oriented j a := entry_right h _ _ _ _
  change (Z).left.toLinearMap ((Z).right.toLinearMap a) = BoolSign.oriented (i ^^ j) a
  rw [r,sign_map,l,sign_sign,Bool.xor_comm]

end CatLib.MatrixCoefficient

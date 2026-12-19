/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:33:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeExtension
public import CatLib.TensorCategory.Module.ExtensionUniqueness
public import CatLib.TensorCategory.RelativeSequence.Pairing
public import CatLib.TensorCategory.Module.RelativeDeligneCompositor

/-! # The balanced action on a marked generating functor -/

@[expose] public section
noncomputable section
namespace CatLib.InducedModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open FiniteTensorCategory FreeModulePresentation
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Monoidal]
    (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
set_option quotPrecheck false
local notation "J" => ExtensionLift.underlying i I


/-- Induce I along the acting tensor functor i. -/
def paired :
    letI := RestrictAction.right i B
    RightExactBalancedFunctor A B M N k := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i N
  let U : RightExactBalancedFunctor A B N N k :=
    ⟨(BalancedBifunctor.leftAction B N).changeBase i,
      BalancedBifunctor.rightExact_leftAction B N k
        (fun n => ⟨inferInstanceAs (PreservesFiniteColimits (actionRight B n)),inferInstance⟩)
        (fun X => ⟨(actionLeft_exact X).2,inferInstance⟩)⟩
  exact ⟨U.obj.pullLeft I.obj,BalancedBifunctor.pullLeft_rightExact I.obj k I.property U⟩

local notation "R" => paired i I

def constraint (a : A) (m : M) : i.obj a ⊙ₗ (J).obj m ≅ (J).obj (a ⊙ₗ m) := by
  letI := RestrictAction.action i N
  exact μₗIso I.obj.toFunctor a m

theorem balance (Y : B) (a : A) (m : M) :
    letI := RestrictAction.right i B
    ((R).obj.balance Y a m).hom = (αₗ Y (i.obj a) ((J).obj m)).hom ≫
      Y ⊴ₗ (constraint i I a m).hom := by
  let := RestrictAction.right i B
  change _ ≫ (𝟙 Y ⊙ₗₘ (constraint i I a m).hom) = _
  rw [id_actionHom]
  rfl

def shifted (X Y : B) (a : A) (m : M) :
    (X ⊗ Y ⊗ i.obj a) ⊙ₗ (J).obj m ⟶ (X ⊗ Y) ⊙ₗ (J).obj (a ⊙ₗ m) := by
  letI := RestrictAction.right i B
  exact (α_ X Y (i.obj a)).inv ⊵ₗ (J).obj m ≫ ((R).obj.balance (X ⊗ Y) a m).hom

theorem shifted_balance (X Y : B) (a : A) (m : M) :
    letI := RestrictAction.right i B
    X ⊴ₗ ((R).obj.balance Y a m).hom ≫ (αₗ X Y ((J).obj (a ⊙ₗ m))).inv =
      (αₗ X (Y ⊗ i.obj a) ((J).obj m)).inv ≫ shifted i I X Y a m := by
  let := RestrictAction.right i B
  unfold shifted
  rw [balance,balance,actionHomRight_comp,Iso.eq_inv_comp,← Category.assoc,
    Iso.comp_inv_eq,Category.assoc,Category.assoc]
  apply (cancel_epi ((α_ X Y (i.obj a)).hom ⊵ₗ (J).obj m)).mp
  rw [hom_inv_actionHomLeft_assoc,associator_actionHom_assoc,tensor_actionHomRight,Category.assoc,
    Category.assoc,Iso.inv_hom_id,Category.comp_id]

end CatLib.InducedModule

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:41:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeFirstBalance
public import CatLib.TensorCategory.Module.RelativeSecondComponents
public import CatLib.TensorCategory.Module.MoritaHom

/-! # Compatibility of the balanced family with both endomorphism actions -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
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
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "G" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "R" => T.secondEnd
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

open DualModuleCategory RightExactModuleFunctor
local notation "U" => RightExactModuleFunctor B M P k
local notation "L" => T.balancedFamily F

/-- Postcomposition by the second action agrees with applying the
endomorphism to the parameter of the balanced family. -/
def familySecond (Y : H) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    (L) ⋙ postcompose M ((T.secondLift F).obj Y) ≅ Y.obj.toFunctor ⋙ (L) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let K := (T.secondLift F).obj Y
  let e (n : N) : ((postcompose M K).obj ((L).obj n)).obj.toFunctor ≅
      ((L).obj (Y.obj.toFunctor.obj n)).obj.toFunctor :=
    NatIso.ofComponents (fun m => T.secondIso Y m n) (fun f => T.second_first Y f n)
  have h (n : N) : IsModuleNatTrans B (e n).hom := by
    intro X m
    exact (Category.assoc _ _ _).trans (T.interchange_app F X Y m n)
  refine NatIso.ofComponents (fun n => ObjectProperty.isoMk _
    (ModuleFunctor.isoMk (e n) (h n) ((h n).inv (e n)))) ?_
  intro n n' f
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact T.second_naturality Y (𝟙 m) f

variable [RigidCategory C] [∀ X : Cᴹᵒᵖ, (actionLeft M X).Linear k]

def familyModule :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := RestrictAction.action (translations F) (U)
    ModuleFunctor C N (U) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := RestrictAction.action (translations F) (U)
  exact { toFunctor := L, linear := T.balancedLinear F }

/-- The comparison with postcomposition respects the full C-module
structure coming from the balancing, including its lineator. -/
def familyInterchange (Y : H) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := RestrictAction.action (translations F) (U)
    (T.familyModule F).comp (RestrictAction.restrict (translations F)
      (equivariantPostcompose M ((T.secondLift F).obj Y))) ≅ Y.obj.comp (T.familyModule F) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := RestrictAction.action (translations F) (U)
  let K := (T.familyModule F).comp (RestrictAction.restrict (translations F)
    (equivariantPostcompose M ((T.secondLift F).obj Y)))
  let D := Y.obj.comp (T.familyModule F)
  let e : K.toFunctor ≅ D.toFunctor := T.familySecond F Y
  have h : IsModuleNatTrans C e.hom := by
    intro x n
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change (𝟙 _ ≫ ((R).obj Y).map (T.tensor.obj.balance m x n).hom) ≫
      (T.secondIso Y m (x ⊙ₗ n)).hom = _
    rw [Category.id_comp]
    exact T.second_balance Y m x n
  exact ModuleFunctor.isoMk e h (h.inv e)

end CatLib.RelativeDeligneTensorProduct

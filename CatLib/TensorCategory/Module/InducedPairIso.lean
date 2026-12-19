/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:34:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedPair

/-! # The induced lineator respects the balancing relation -/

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
local notation "R" => paired i I
variable {P : Type*} [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalLeftAction B P] [LinearModuleCategory B P k]
    (I' : letI := RestrictAction.action i P; RightExactModuleFunctor A M P k)
    (H : N ⥤ P)
    (e : letI := RestrictAction.right i B
         (paired i I).obj.postcompose H ≅ (paired i I').obj)
local notation "K" => ExtensionLift.underlying i I'
local notation "S" => paired i I'

def underlyingIso : pair B (J) ⋙ H ≅ pair B (K) := by
  letI := RestrictAction.right i B
  exact BalancedBifunctor.forget.mapIso e

local notation "δ" => underlyingIso i I I' H e

theorem shifted_naturality (X Y : B) (a : A) (m : M) :
    H.map (shifted i I X Y a m) ≫ (δ).hom.app (X ⊗ Y,a ⊙ₗ m) =
      (δ).hom.app (X ⊗ Y ⊗ i.obj a,m) ≫ shifted i I' X Y a m := by
  let := RestrictAction.right i B
  have q := (δ).hom.naturality ((α_ X Y (i.obj a)).inv ×ₘ 𝟙 m)
  change H.map (_ ⊙ₗₘ (J).map (𝟙 m)) ≫ _ = _ ≫ (_ ⊙ₗₘ (K).map (𝟙 m)) at q
  rw [CategoryTheory.Functor.map_id,actionHom_id,CategoryTheory.Functor.map_id,actionHom_id] at q
  unfold shifted
  rw [H.map_comp,Category.assoc,← Category.assoc ((δ).hom.app _),← q,Category.assoc]
  exact congrArg (H.map ((α_ X Y (i.obj a)).inv ⊵ₗ (J).obj m) ≫ ·)
    (e.hom.comm (X ⊗ Y) a m)

/-- The lineator on pairs extends across the balancing by A. -/
def pairIso (X : B) :
    letI := RestrictAction.right i B
    (R).obj.postcompose (H ⋙ actionLeft P X) ≅
      (R).obj.postcompose (actionLeft N X ⋙ H) := by
  letI := RestrictAction.right i B
  refine BalancedBifunctor.isoMk (onPairs (K) H (δ) X) ?_
  intro Y a m
  exact ModuleFunctor.inducedLineator_naturality H
    (orbit (C := B) (J) m) (orbit (C := B) (K) m) (fun Y => (δ).app (Y,m))
    (F' := orbit (C := B) (J) (a ⊙ₗ m)) (G' := orbit (C := B) (K) (a ⊙ₗ m))
    (fun Z => (δ).app (Z,a ⊙ₗ m))
    (m := Y ⊗ i.obj a) (n := Y) X ((R).obj.balance Y a m).hom
    ((S).obj.balance Y a m).hom (shifted i I X Y a m) (shifted i I' X Y a m)
    (e.hom.comm Y a m) (shifted_naturality i I I' H e X Y a m)
    (shifted_balance i I X Y a m) (shifted_balance i I' X Y a m)

end CatLib.InducedModule

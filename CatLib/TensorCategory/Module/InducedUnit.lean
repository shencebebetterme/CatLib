/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:35:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedLinearity

/-! # Restriction to the unit of a balanced induction pairing -/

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

local notation "δ" => underlyingIso i I I' H e
local notation "u₀" => (𝟙_ B)

def atUnit : (J) ⋙ H ≅ (K) :=
  Functor.isoWhiskerRight (FreeModulePresentation.atUnit (C := B) (J)).symm H ≪≫
    Functor.isoWhiskerLeft (Prod.sectR (𝟙_ B) M) (δ) ≪≫
    FreeModulePresentation.atUnit (C := B) (K)

local notation "u₁" => atUnit i I I' H e

theorem atUnit_app (m : M) :
    H.map (λₗ[B] ((J).obj m)).hom ≫ (u₁).hom.app m =
      (δ).hom.app (𝟙_ B,m) ≫ (λₗ[B] ((K).obj m)).hom := by
  change _ ≫ H.map (λₗ[B] ((J).obj m)).inv ≫ _ = _
  rw [← H.map_comp_assoc,Iso.hom_inv_id,H.map_id,Category.id_comp]
  rfl


theorem left_unit (a : A) (m : M) :
    letI := RestrictAction.right i B
    ((R).obj.balance (𝟙_ B) a m).hom ≫ (λₗ[B] ((J).obj (a ⊙ₗ m))).hom =
      (λ_ (i.obj a)).hom ⊵ₗ (J).obj m ≫ (constraint i I a m).hom := by
  let := RestrictAction.right i B
  rw [balance,Category.assoc,← actionUnitIso_hom_naturality,leftUnitor_actionHom,Category.assoc]

theorem atUnit_balanced (a : A) (m : M) :
    H.map (constraint i I a m).hom ≫ (u₁).hom.app (a ⊙ₗ m) =
      (δ).hom.app (i.obj a,m) ≫ (constraint i I' a m).hom := by
  let := RestrictAction.right i B
  let f := (λ_ (i.obj a)).hom
  have q := (δ).hom.naturality (f ×ₘ 𝟙 m)
  change H.map (f ⊙ₗₘ (J).map (𝟙 m)) ≫ _ = _ ≫ (f ⊙ₗₘ (K).map (𝟙 m)) at q
  rw [CategoryTheory.Functor.map_id,actionHom_id,CategoryTheory.Functor.map_id,actionHom_id] at q
  have b : H.map ((R).obj.balance (𝟙_ B) a m).hom ≫ (δ).hom.app (𝟙_ B,a ⊙ₗ m) =
      (δ).hom.app (𝟙_ B ⊗ i.obj a,m) ≫ ((S).obj.balance (𝟙_ B) a m).hom :=
    e.hom.comm _ _ _
  apply (cancel_epi (H.map (f ⊵ₗ (J).obj m))).mp
  rw [← Category.assoc,← H.map_comp,← left_unit,H.map_comp,Category.assoc,atUnit_app,
    ← Category.assoc,b,Category.assoc,left_unit,← Category.assoc (H.map _),q,Category.assoc]

variable [H.LeftLinear B]
    (fac : ∀ (X Y : B) (m : M),
      μₗ H X (Y ⊙ₗ (ExtensionLift.underlying i I).obj m) ≫ H.map (αₗ X Y ((ExtensionLift.underlying i I).obj m)).inv ≫ (underlyingIso i I I' H e).hom.app (X ⊗ Y,m) =
        X ⊴ₗ (underlyingIso i I I' H e).hom.app (Y,m) ≫ (αₗ X Y ((ExtensionLift.underlying i I').obj m)).inv)

include fac in
theorem atUnit_action (X : B) (m : M) :
    μₗ H X ((J).obj m) ≫ (δ).hom.app (X,m) = X ⊴ₗ (u₁).hom.app m := by
  let f := (ρ_ X).hom
  have q := (δ).hom.naturality (f ×ₘ 𝟙 m)
  change H.map (f ⊙ₗₘ (J).map (𝟙 m)) ≫ _ = _ ≫ (f ⊙ₗₘ (K).map (𝟙 m)) at q
  rw [CategoryTheory.Functor.map_id,actionHom_id,CategoryTheory.Functor.map_id,actionHom_id] at q
  have h := congrArg (· ≫ f ⊵ₗ (K).obj m) (fac X (𝟙_ B) m)
  simp only [Category.assoc] at h
  erw [← q] at h
  simp only [f,rightUnitor_actionHom,← H.map_comp_assoc,Iso.inv_hom_id_assoc] at h
  apply (cancel_epi (X ⊴ₗ H.map (λₗ[B] ((J).obj m)).hom)).mp
  rw [μₗ_naturality_right_assoc,← actionHomRight_comp,atUnit_app,actionHomRight_comp]
  exact h

include fac in
theorem atUnit_linear (a : A) (m : M) :
    (μₗ H (i.obj a) ((J).obj m) ≫ H.map (constraint i I a m).hom) ≫
        (u₁).hom.app (a ⊙ₗ m) =
      i.obj a ⊴ₗ (u₁).hom.app m ≫ (constraint i I' a m).hom := by
  rw [Category.assoc,atUnit_balanced,← Category.assoc,atUnit_action i I I' H e fac]

end CatLib.InducedModule

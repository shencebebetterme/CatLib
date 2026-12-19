/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:46:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedComparison

/-! # The comparison on the tensor unit -/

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
variable {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalLeftAction B P] [LinearModuleCategory B P k]
    (I' : letI := RestrictAction.action i P; RightExactModuleFunctor A M P k)
    (H : N ⥤ P)
    {D : Type*} [Category* D] [MonoidalCategory D]
    (f : D ⥤ B) [f.Monoidal]
    (d : letI := RestrictAction.action f N; letI := RestrictAction.action f P
         H.LeftLinear D)
    (w : ExtensionLift.underlying i I ⋙ H ≅ ExtensionLift.underlying i I')
local notation "K" => ExtensionLift.underlying i I'
local notation "S" => paired i I'

local notation "d₀" => (letI := RestrictAction.action f N; letI := RestrictAction.action f P
  letI := d; μₗIso (C := D) H)

open Functor.OplaxMonoidal
variable (e : letI := RestrictAction.right i B
         (paired i I).obj.postcompose H ≅ (paired i I').obj)
local notation "δ" => underlyingIso i I I' H e

theorem comparison_unit
    (v : ∀ (X : D) (m : M), (δ).hom.app (f.obj X,m) =
      (d₀ X ((J).obj m)).inv ≫ f.obj X ⊴ₗ w.hom.app m) :
    atUnit i I I' H e = w := by
  let := RestrictAction.action f N
  let := RestrictAction.action f P
  let := d
  apply Iso.ext
  ext m
  let b := η f
  have q := (δ).hom.naturality (b ×ₘ 𝟙 m)
  change H.map (b ⊙ₗₘ (J).map (𝟙 m)) ≫ _ = _ ≫ (b ⊙ₗₘ (K).map (𝟙 m)) at q
  rw [CategoryTheory.Functor.map_id,actionHom_id,CategoryTheory.Functor.map_id,actionHom_id] at q
  apply (cancel_epi (H.map (λₗ[B] ((J).obj m)).hom)).mp
  rw [atUnit_app]
  apply (cancel_epi (H.map (b ⊵ₗ (J).obj m))).mp
  erw [← Category.assoc,q,Category.assoc,v,Category.assoc,← H.map_comp_assoc]
  change δₗ H (𝟙_ D) ((J).obj m) ≫ (𝟙_ D) ⊴ₗ w.hom.app m ≫ (λₗ[D] ((K).obj m)).hom =
    H.map (λₗ[D] ((J).obj m)).hom ≫ w.hom.app m
  rw [← actionUnitIso_hom_naturality]
  rw [μₗ_unitality,Category.assoc,δₗ_comp_μₗ_assoc]

end CatLib.InducedModule

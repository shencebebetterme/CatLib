/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:44:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedRestriction
public import CatLib.TensorCategory.Module.FreeRelativeProduct

/-! # Extending a slice comparison across a free right factor -/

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

def onFactor :
    (CategoryTheory.Prod.swap M D ⋙ f.prod (𝟭 M)) ⋙ pair B (J) ⋙ H ≅
    (CategoryTheory.Prod.swap M D ⋙ f.prod (𝟭 M)) ⋙ pair B (K) := by
  letI := RestrictAction.action f N
  letI := RestrictAction.action f P
  letI := d
  refine NatIso.ofComponents (fun p => (μₗIso H p.2 ((J).obj p.1)).symm ≪≫
    (actionLeft P (f.obj p.2)).mapIso (w.app p.1)) ?_
  rintro ⟨m,X⟩ ⟨n,Y⟩ ⟨g,b⟩
  change H.map (f.map b ⊙ₗₘ (J).map g) ≫ (δₗ H Y ((J).obj n) ≫ f.obj Y ⊴ₗ w.hom.app n) =
    (δₗ H X ((J).obj m) ≫ f.obj X ⊴ₗ w.hom.app m) ≫ (f.map b ⊙ₗₘ (K).map g)
  have h := line_map (I := J) b g H
  rw [actionHom_def,actionHom_def] at h ⊢
  apply (cancel_epi (μₗ H X ((J).obj m))).mp
  erw [← Category.assoc,h]
  simp only [Category.assoc,μₗ_comp_δₗ_assoc]
  change b ⊵ₗ H.obj ((J).obj m) ≫ Y ⊴ₗ H.map ((J).map g) ≫ Y ⊴ₗ w.hom.app n =
    X ⊴ₗ w.hom.app m ≫ b ⊵ₗ (K).obj m ≫ Y ⊴ₗ (K).map g
  have q : H.map ((J).map g) ≫ w.hom.app n = w.hom.app m ≫ (K).map g := w.hom.naturality g
  erw [← actionHomRight_comp,q,actionHomRight_comp,action_exchange_assoc]
  rfl

variable [Abelian D] [Linear k D]
    (free : letI := RestrictAction.right i B; FreeBalanced.Free.{v,u} k A f)
    (r : rightExactLinear k N P H)
    (t : letI := RestrictAction.right i B
      ∀ X : A, rightExactLinear k B B (MonoidalRightAction.actionRight B X))

include d w free r t in
theorem comparison :
    letI := RestrictAction.right i B
    ∃ e : (R).obj.postcompose H ≅ (S).obj, ∀ (X : D) (m : M),
      (underlyingIso i I I' H e).hom.app (f.obj X,m) =
        (d₀ X ((J).obj m)).inv ≫ f.obj X ⊴ₗ w.hom.app m := by
  let := RestrictAction.right i B
  let F := FreeBalanced.restrict M free P
  let := FreeBalanced.restrict_faithful M free P
  let := FreeBalanced.restrict_full (L := M) (W := P) free t
  let U := (relativeDeligneRestriction P k (R)).obj ⟨H,r⟩
  let z : F.obj U ≅ F.obj (S) := ObjectProperty.isoMk _ (onFactor i I I' H f d w)
  refine ⟨(rightExactBalanced A B M P k).ι.mapIso (F.preimageIso z),?_⟩
  intro X m
  have h : F.map (F.preimageIso z).hom = z.hom := by
    rw [Functor.preimageIso_hom,F.map_preimage]
  exact congrArg (fun g : F.obj U ⟶ F.obj (S) => g.hom.app (m,X)) h

end CatLib.InducedModule

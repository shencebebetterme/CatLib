/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:47:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedComparisonUnit

/-! # Extension of the lineator from one factor of a factorization -/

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

variable [Abelian D] [Linear k D]
    (free : letI := RestrictAction.right i B; FreeBalanced.Free.{v,u} k A f)
    (r : rightExactLinear k N P H)
    (t : letI := RestrictAction.right i B
      ∀ X : A, rightExactLinear k B B (MonoidalRightAction.actionRight B X))

variable (univ : letI := RestrictAction.right i B
    ∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear k D],
      (relativeDeligneRestriction D k (paired i I)).IsEquivalence)
variable (freeN : letI := RestrictAction.action f N
    IsFree.{v,u} k D (ExtensionLift.underlying i I))

include d freeN r in
theorem agree [H.LeftLinear B]
    (v : ∀ X m, μₗ H (f.obj X) ((J).obj m) = (d₀ X ((J).obj m)).hom) :
    ∀ X n, μₗ H (f.obj X) n = (d₀ X n).hom := by
  let := RestrictAction.action f N
  let := RestrictAction.action f P
  let F := RestrictAction.restrict f (show ModuleFunctor B N P from
    { toFunctor := H, linear := inferInstance })
  let G : ModuleFunctor D N P := { toFunctor := H, linear := d }
  let z : F.toFunctor ⟶ G.toFunctor := 𝟙 H
  have l (X : D) : rightExactLinear k N N (actionLeft N X) :=
    ⟨(actionLeft_exact (f.obj X)).2,LinearModuleCategory.linear_left (f.obj X)⟩
  have l' (X : D) : rightExactLinear k P P (actionLeft P X) :=
    ⟨(actionLeft_exact (f.obj X)).2,LinearModuleCategory.linear_left (f.obj X)⟩
  have h : IsModuleNatTrans D z := by
    refine freeN.equivariant l l' (Functor.whiskerLeft (J) z) z ?_ r r
    intro X m
    change _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _
    rw [Category.comp_id,actionHomRight_id,Category.id_comp]
    exact v X m
  intro X n
  have a := h X n
  change _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _ at a
  rw [Category.comp_id,actionHomRight_id,Category.id_comp] at a
  exact a

include d w free r t univ freeN in
/-- Extend the lineator of H for the free factor f to the whole middle
category. On the other factor the given slice comparison is linear. -/
theorem extend_lineator :
    ∃ _ : H.LeftLinear B,
      (∀ X n, μₗ H (f.obj X) n = (d₀ X n).hom) ∧
      ∀ a m, (μₗ H (i.obj a) ((J).obj m) ≫ H.map (constraint i I a m).hom) ≫
          w.hom.app (a ⊙ₗ m) = i.obj a ⊴ₗ w.hom.app m ≫ (constraint i I' a m).hom := by
  let := RestrictAction.right i B
  obtain ⟨e,v⟩ := comparison i I I' H f d w free r t
  have q := comparison_unit i I I' H f d w e v
  obtain ⟨lin,fac⟩ := linear i I I' H e univ r
  refine ⟨lin,agree i I H f d r freeN ?_,?_⟩
  · intro X m
    have b := atUnit_action i I I' H e fac (f.obj X) m
    rw [q,v,← Category.assoc] at b
    apply (cancel_mono (d₀ X ((J).obj m)).inv).mp
    rw [Iso.hom_inv_id]
    exact (cancel_mono (f.obj X ⊴ₗ w.hom.app m)).mp (b.trans (Category.id_comp _).symm)
  · rw [← q]
    exact atUnit_linear i I I' H e fac

end CatLib.InducedModule

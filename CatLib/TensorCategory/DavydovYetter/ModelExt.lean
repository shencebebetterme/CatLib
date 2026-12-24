/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:41:31 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.AbsoluteExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Ordinary Ext in an equivalent model of the relative center
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
open Abelian
universe w
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (ss : ∀ V : D, IsFiniteSemisimple V)
  {M : Type*} [Category* M] [Abelian M] [Linear k M] [EnoughProjectives M] [HasExt.{w} M]
  (e : M ≌ RelativeCenter F) [e.functor.Additive] [e.functor.Linear k]
  (X Y Z : M) (m n : ℕ)
local notation "E" => CategoryTheory.Equivalence.functor e
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p (CategoryTheory.Functor.obj (E) X) (CategoryTheory.Functor.obj (E) Y)) n

/-- A linear presentation of the relative center computes DY cohomology
over a semisimple target using ordinary Ext in the presenting category. -/
def modelExtEquiv : H X Y n ≃ₗ[k] Ext.{w} X Y n := by
  have : EnoughProjectives (RelativeCenter F) := e.enoughProjectives_iff.mp inferInstance
  have : HasExt.{v} (RelativeCenter F) := hasExt_of_enoughProjectives _
  exact (ordinaryExtEquiv k p ((E).obj X) ((E).obj Y) n ss).trans
    (LinearEquiv.ofBijective ((E).mapExtLinearMap k X Y n)
      ((E).mapExt_bijective_of_preservesProjectiveObjects X Y n)).symm

section
variable [HasExt.{v} (RelativeCenter F)]

theorem map_modelExtEquiv (x : H X Y n) :
    Ext.mapExactFunctor.{w,v} (E) (modelExtEquiv k p ss e X Y n x) =
      toExt k p ((E).obj X) ((E).obj Y) n x := by
  let l := LinearEquiv.ofBijective ((E).mapExtLinearMap k X Y n)
    ((E).mapExt_bijective_of_preservesProjectiveObjects X Y n)
  exact l.apply_symm_apply (toExt k p ((E).obj X) ((E).obj Y) n x)

end

theorem modelExtEquiv_yoneda (x : H X Y m) (y : H Y Z n) :
    modelExtEquiv k p ss e X Z (m+n)
      (yoneda k p ((E).obj X) ((E).obj Y) ((E).obj Z) m n x y) =
      (modelExtEquiv k p ss e X Y m x).comp (modelExtEquiv k p ss e Y Z n y) rfl := by
  have : EnoughProjectives (RelativeCenter F) := e.enoughProjectives_iff.mp inferInstance
  have : HasExt.{v} (RelativeCenter F) := hasExt_of_enoughProjectives _
  apply ((E).mapExt_bijective_of_preservesProjectiveObjects X Z (m+n)).injective
  rw [CategoryTheory.Functor.mapExtAddHom_apply, CategoryTheory.Functor.mapExtAddHom_apply,
    map_modelExtEquiv, Ext.mapExactFunctor_comp, map_modelExtEquiv, map_modelExtEquiv]
  exact toExt_yoneda k p ((E).obj X) ((E).obj Y) ((E).obj Z) m n x y

/-- A family of Ext identifications preserving every Yoneda product. -/
def PreservesYoneda (cmp : ∀ (X Y : M) (n : ℕ), H X Y n ≃ₗ[k] Ext.{w} X Y n) : Prop :=
  ∀ (X Y Z : M) (m n : ℕ) (x : H X Y m) (y : H Y Z n),
    cmp X Z (m+n) (yoneda k p ((E).obj X) ((E).obj Y) ((E).obj Z) m n x y) =
      (cmp X Y m x).comp (cmp Y Z n y) rfl

theorem modelExtEquiv_preserves :
    PreservesYoneda k p e (modelExtEquiv k p ss e) :=
  modelExtEquiv_yoneda k p ss e

end CatLib.DavydovYetter.Bar

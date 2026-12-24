/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:49:06 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.OneExtension
public import CatLib.TensorCategory.DavydovYetter.YonedaProduct
public import CatLib.CategoryTheory.Homological.Relative.AbsoluteYoneda
public import CatLib.CategoryTheory.Homological.Relative.SemisimpleTarget
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Davydov–Yetter products in ordinary Ext

In a semisimple target category, the signed concatenation of
representatives computes ordinary Ext multiplication in the relative
center. For arbitrary targets the comparison still respects products.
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
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B E : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)

open Abelian
universe w
variable [HasExt.{w} (RelativeCenter F)]

/-- The canonical comparison in the relative center. -/
def toExt : H A B n →ₗ[k] Ext.{w} A B n :=
  ((L A).absolute k B n).comp (cohomologyEquiv k p A B n).symm.toLinearMap

theorem toExt_one : toExt k p A B 1 = toExtension k p A B := by
  ext x
  let y := (cohomologyEquiv k p A B 1).symm x
  change (L A).absolute k B (0+1) y = (L A).toExtension k B 0 y
  rw [Augmented.Resolves.absolute_succ, Augmented.Resolves.segment]
  exact Ext.mk₀_id_comp _

theorem toExt_yoneda (x : H A B m) (y : H B E n) :
    toExt k p A E (m+n) (yoneda k p A B E m n x y) =
      (toExt k p A B m x).comp (toExt k p B E n y) rfl := by
  let u := (cohomologyEquiv k p A B m).symm x
  let v := (cohomologyEquiv k p B E n).symm y
  change (L A).absolute k E (m+n) ((cohomologyEquiv k p A E (m+n)).symm
    (cohomologyEquiv k p A E (m+n) (Augmented.yoneda k (L A) (L B) u v))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (L A).absolute_yoneda p.adjunction k u v

theorem toExt_productCycle (g : cycles k p A B m) (f : cycles k p B E n) :
    toExt k p A E (m+n) (classOf k p A E (m+n) (productCycle k p A B E m n g f)) =
      (toExt k p A B m (classOf k p A B m g)).comp
        (toExt k p B E n (classOf k p B E n f)) rfl := by
  rw [← yoneda_classOf, toExt_yoneda]

/-- FGS Example 2.3 and Corollary 4.7. -/
def ordinaryExtEquiv (ss : ∀ V : D, IsFiniteSemisimple V) :
    H A B n ≃ₗ[k] Ext.{w} A B n :=
  (cohomologyEquiv k p A B n).symm.trans
    (CatLib.Bar.ordinaryExtEquiv p.adjunction k A B n ss)

theorem ordinaryExtEquiv_apply (ss : ∀ V : D, IsFiniteSemisimple V) (x : H A B n) :
    ordinaryExtEquiv k p A B n ss x = toExt k p A B n x := rfl

end CatLib.DavydovYetter.Bar

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:50:31 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.CategoryTheory.Homological.Bar.ExtOne
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Degree one and extensions in the relative center
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

open Abelian
universe w
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)


variable [HasExt.{w} (RelativeCenter F)]
local notation "h" => CatLib.Bar.resolution p.adjunction A

/-- An ordinary extension of central objects attached to a DY class. -/
def toExtension :
    (complex k p A B).homology 1 →ₗ[k] Ext.{w} A B 1 :=
  ((h).toExtension k B 0).comp (relativeExtEquiv k p A B 1).symm.toLinearMap

theorem toExtension_injective : Function.Injective (toExtension k p A B) :=
  ((h).toExtension_injective k B 0).comp (relativeExtEquiv k p A B 1).symm.injective

/-- Precisely the extensions split in the target category occur. -/
theorem extClass_mem_range {V : RelativeCenter F} {i : B ⟶ V} {q : V ⟶ A}
    {w : i ≫ q = 0} (s : (ShortComplex.mk i q w).ShortExact) :
    s.extClass ∈ LinearMap.range (toExtension k p A B) ↔
      IsSplitEpi ((RelativeCenter.forget F).map q) := by
  rw [toExtension, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range _)]
  exact (h).extClass_mem_range k B 0 s

/-- FGS Proposition 4.8, with general coefficients. -/
theorem one_vanishing [Subsingleton (Ext.{w} A B 1)] :
    IsZero ((complex k p A B).homology 1) := by
  let := (toExtension_injective k p A B).subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end CatLib.DavydovYetter.Bar

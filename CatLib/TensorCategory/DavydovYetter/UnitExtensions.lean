/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:50:55 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.OneExtension
public import CatLib.TensorCategory.DavydovYetter.FiniteCenter
public import CatLib.TensorCategory.UnitSelfExtension
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.TensorCategory.Center.RelativeRigid
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The first Davydov–Yetter group in characteristic zero

A finite multitensor source suffices, and the field need not
be algebraically closed.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [RigidCategory C] [FiniteTensorCategory k D]
  (F : C ⥤ D) [F.Monoidal]

local notation "J" => 𝟙_ (RelativeCenter F)

omit [RigidCategory C] in
/-- The unit of the relative center is simple. -/
theorem simple_unit : Simple (J) := by
  let : Simple ((RelativeCenter.forget F).obj (J)) :=
    RingCategory.simpleUnit k (C := D)
  exact (RelativeCenter.forget F).simple_of_simple_obj _

variable [CharZero k]

/-- FGS Proposition 4.8 for a finite tensor target, assuming only
rigidity of the source and existence of the centralizer. -/
theorem first_vanishing (p : HopfDouble.Relative F) :
    IsZero ((complex k p (J) (J)).homology 1) := by
  let := finite_center k p
  let : IsMultitensorCategory k (RelativeCenter F) := {}
  let := simple_unit k F
  let := HasExt.standard (RelativeCenter F)
  let := UnitExtension.subsingleton_ext_one k (C := RelativeCenter F)
  exact one_vanishing k p (J) (J)

end CatLib.DavydovYetter.Bar

namespace CatLib.DavydovYetter.Bar
open CategoryTheory Limits MonoidalCategory
variable (k : Type*) [Field k] [CharZero k] {C D : Type*} [Category* C] [Category* D]
  [FiniteMultitensorCategory k C] [FiniteTensorCategory k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [PreservesFiniteColimits F]

/-- Vanishing for a right exact linear strong monoidal functor
between finite categories, without a chosen centralizer. -/
theorem finite_first_vanishing :
    IsZero ((complex k (HopfDouble.finiteRelative k F)
      (𝟙_ (RelativeCenter F)) (𝟙_ (RelativeCenter F))).homology 1) :=
  first_vanishing k F _

end CatLib.DavydovYetter.Bar

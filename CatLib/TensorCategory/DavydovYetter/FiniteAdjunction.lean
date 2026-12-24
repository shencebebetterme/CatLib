/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:24:14 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Adjunction
public import CatLib.TensorCategory.DavydovYetter.RelativeExt
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The canonical coefficient for a right exact tensor functor with finite source
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory D]
  [MonoidalCategory C] [RigidCategory C] [RigidCategory D]
  [Abelian C] [Abelian D] [MonoidalPreadditive C] [MonoidalPreadditive D]

open HopfDouble

/-- The central object induced from the unit, with the adjunction
and both centralizers supplied by finiteness. -/
def finiteCoregular (k : Type*) [Field k] (F : C ⥤ D) [F.Monoidal]
    [Linear k C] [Linear k D] [FiniteAbelianCategory k C] [LocallyFinite k D]
    [F.Additive] [F.Linear k] [PreservesFiniteColimits F] :
    RelativeCenter (𝟭 C) :=
  letI := FiniteRightAdjoint.isLeftAdjoint k F
  coregular (Adjunction.ofIsLeftAdjoint F)

/-- The comparison with coefficients in the canonical central object
needs no choices of adjunctions or coends in the finite setting. -/
def finiteCoregularIso (k : Type*) [Field k] (F : C ⥤ D) [F.Monoidal]
    [Linear k C] [Linear k D] [FiniteAbelianCategory k C] [LocallyFinite k D]
    [MonoidalLinear k C] [MonoidalLinear k D]
    [F.Additive] [F.Linear k] [PreservesFiniteColimits F] :
    complex k (finiteRelative k F) (𝟙_ (RelativeCenter F)) (𝟙_ (RelativeCenter F)) ≅
      complex k (finiteRelative k (𝟭 C)) (𝟙_ (RelativeCenter (𝟭 C))) (finiteCoregular k F) :=
  letI := FiniteRightAdjoint.isLeftAdjoint k F
  coregularIso k (Adjunction.ofIsLeftAdjoint F) _ _

end CatLib.DavydovYetter.Bar

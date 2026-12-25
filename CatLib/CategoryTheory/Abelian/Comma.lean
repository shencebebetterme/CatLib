/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:14:30 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Limits.Comma
public import CatLib.CategoryTheory.Abelian.ConservativeFunctor

/-! # Abelian comma categories

When `L` is right exact and `R` is left exact, both projections of
`Comma L R` are exact. They jointly detect the coimage comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.CommaExact
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  (L : A ⥤ C) (R : B ⥤ C)

/-- A map of comma objects is invertible when both coordinates are. -/
theorem iso_of_components {X Y : Comma L R} (f : X ⟶ Y) [IsIso f.left] [IsIso f.right] :
    IsIso f := by
  let e : X ≅ Y := Comma.isoMk (asIso f.left) (asIso f.right) f.w
  exact e.isIso_hom

section
variable (J : Type*) [Category* J] [HasLimitsOfShape J A] [HasLimitsOfShape J B]
  [PreservesLimitsOfShape J R]

theorem preserves_fst : PreservesLimitsOfShape J (Comma.fst L R) where
  preservesLimit :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)

theorem preserves_snd : PreservesLimitsOfShape J (Comma.snd L R) where
  preservesLimit :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)

end

variable [Abelian A] [Abelian B] [Preadditive C] [L.Additive] [R.Additive]
  [PreservesFiniteColimits L] [PreservesFiniteLimits R]

scoped instance finiteLimitsFst : PreservesFiniteLimits (Comma.fst L R) where
  preservesFiniteLimits J _ _ := preserves_fst L R J

scoped instance finiteLimitsSnd : PreservesFiniteLimits (Comma.snd L R) where
  preservesFiniteLimits J _ _ := preserves_snd L R J

scoped instance finiteColimitsFst : PreservesFiniteColimits (Comma.fst L R) where
  preservesFiniteColimits _ _ _ := inferInstance

scoped instance finiteColimitsSnd : PreservesFiniteColimits (Comma.snd L R) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- The comma category is abelian without requiring exactness on
the opposite sides of the two functors. -/
scoped instance abelian : Abelian (Comma L R) := by
  letI comparison {X Y : Comma L R} (f : X ⟶ Y) :
      IsIso (Abelian.coimageImageComparison f) := by
    have l : IsIso ((Comma.fst L R).map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso
        (Abelian.PreservesCoimageImageComparison.iso (Comma.fst L R) f).hom).mpr inferInstance
    have r : IsIso ((Comma.snd L R).map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso
        (Abelian.PreservesCoimageImageComparison.iso (Comma.snd L R) f).hom).mpr inferInstance
    exact @iso_of_components _ _ _ _ _ _ L R _ _ _ l r
  exact Abelian.ofCoimageImageComparisonIsIso

end CatLib.CommaExact

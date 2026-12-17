/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:32:50 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! # Detecting abelianness by a conservative functor

The comparison coimage(f) ⟶ image(f) becomes invertible under an additive
functor preserving finite limits and colimits into an abelian category.
This applies to forgetful functors from both monad algebras and centers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits

/-- A conservative additive functor preserving finite limits and colimits into an
abelian category detects that all coimage-image comparisons are isomorphisms. -/
@[instance_reducible] def abelianOfConservativeFunctor
    {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [HasFiniteLimits A] [HasFiniteColimits A] [Abelian B] (F : A ⥤ B) [F.Additive]
    [F.ReflectsIsomorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Abelian A := by
  letI comparison {X Y : A} (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    let : IsIso (F.map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso F f).hom).mpr
        inferInstance
    exact isIso_of_reflects_iso _ F
  exact Abelian.ofCoimageImageComparisonIsIso

end CatLib

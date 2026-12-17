/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:57:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.Algebra.Group.Units.Defs

/-! # The object group of a categorical group (EGNO 2.11.5)

The skeleton carries Mathlib's transported monoidal structure. In a skeletal
category an isomorphism of objects gives an equality, so tensor inverses
make the monoid of objects into a group.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsCategoricalGroup
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] (h : IsCategoricalGroup C)

include h in
/-- The categorical group hypothesis passes to the monoidal skeleton. -/
theorem skeleton : IsCategoricalGroup (Skeleton C) where
  groupoid := by
    have := h.groupoid
    exact isGroupoid_of_reflects_iso (skeletonEquivalence C).functor
  invertible X := by
    let E := skeletonEquivalence C
    have he : X = E.inverse.obj (E.functor.obj X) := skeleton_skeletal C ⟨E.unitIso.app X⟩
    exact he.symm ▸ (h.invertible (E.functor.obj X)).map E.inverse

/-- On a skeletal categorical group the object group is given by tensor product. -/
@[instance_reducible] def groupOfSkeletal (s : Skeletal C) : Group C :=
  letI := monoidOfSkeletalMonoidal s
  groupOfIsUnit fun X => by
    obtain ⟨Y, r, l⟩ := h.invertible X
    exact ⟨⟨X, Y, s r, s l⟩, rfl⟩

/-- Isomorphism classes of objects with their tensor product. -/
@[instance_reducible] def objectGroup : Group (Skeleton C) :=
  h.skeleton.groupOfSkeletal (skeleton_skeletal C)

end CatLib.IsCategoricalGroup

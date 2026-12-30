/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:39:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleReflection
public import CatLib.CategoryTheory.Monoidal.SkeletonUnits
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Conservative tensor functors reflect tensor invertibility

It is enough for the object in the source to have a right dual. After
applying the functor, invertibility of the object implies invertibility
of the evaluation and coevaluation maps of that dual pair.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.ReflectsIsomorphisms]

theorem isTensorInvertible_map_iff_of_pairing (X Y : C) [ExactPairing X Y] :
    IsTensorInvertible (F.obj X) ↔ IsTensorInvertible X :=
  ⟨IsTensorInvertible.of_map_of_pairing F Y, fun h => h.map F⟩

theorem isTensorInvertible_map_iff_of_conservative (X : C) [HasRightDual X] :
    IsTensorInvertible (F.obj X) ↔ IsTensorInvertible X :=
  (isTensorInvertible_iff_map F X).symm

/-- On the group of invertible classes the image is cut out by the
essential image on objects. -/
theorem mem_map_units_range_iff [RightRigidCategory C] (u : (Skeleton D)ˣ) :
    u ∈ (Units.map (Skeleton.monoidHom F)).range ↔ F.essImage ((fromSkeleton D).obj u.val) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(fromSkeleton C).obj x.val, ⟨(fromSkeletonToSkeletonIso _).symm⟩⟩
  · rintro ⟨X, ⟨i⟩⟩
    have h := (isTensorInvertible_map_iff_of_conservative F X).mp
      ((TensorIdentityAut.invertibleRepresentative u).of_iso i.symm)
    refine ⟨h.classOf, ?_⟩
    rw [IsTensorInvertible.map_classOf]
    apply Units.ext
    exact (congr_toSkeleton_of_iso i).trans (toSkeleton_fromSkeleton_obj _)

end CatLib

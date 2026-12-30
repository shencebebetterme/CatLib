/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:39:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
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
    IsTensorInvertible (F.obj X) ↔ IsTensorInvertible X := by
  let := mapExactPairing F X Y
  rw [isTensorInvertible_iff_pairing_isIso (F.obj X) (F.obj Y),
    isTensorInvertible_iff_pairing_isIso X Y]
  change IsIso (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) ∧
    IsIso (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ↔ _
  simp only [isIso_comp_left_iff, isIso_comp_right_iff, isIso_iff_of_reflects_iso]

theorem isTensorInvertible_map_iff_of_conservative (X : C) [HasRightDual X] :
    IsTensorInvertible (F.obj X) ↔ IsTensorInvertible X :=
  isTensorInvertible_map_iff_of_pairing F X (Xᘁ)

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

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:38:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # Finiteness and functoriality of tensor-invertible classes

The finiteness argument is taken from Ce Shen's proof of finite order
for an invertible object, previously in `RadfordPowerFinite`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A full embedding is injective on the group of invertible classes. -/
theorem injective_map_units (F : C ⥤ D) [F.Monoidal] (ff : F.FullyFaithful) :
    Function.Injective (Units.map (Skeleton.monoidHom F)) := by
  intro x y eq
  have h : toSkeleton (F.obj ((fromSkeleton C).obj x.val)) = toSkeleton (F.obj ((fromSkeleton C).obj y.val)) := congrArg Units.val eq
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  apply Units.ext
  simpa only [toSkeleton_fromSkeleton_obj] using
    toSkeleton_eq_toSkeleton_iff.mpr ⟨ff.preimageIso e⟩

variable [HasZeroMorphisms C] [Simple (𝟙_ C)] [Finite (SimpleClass C)]

/-- There are finitely many tensor-invertible classes when there are
finitely many simple classes and the unit is simple. -/
theorem finite_tensorUnits : Finite (Skeleton C)ˣ := by
  let obj (u : (Skeleton C)ˣ) := (fromSkeleton C).obj ↑u
  have val (u : (Skeleton C)ˣ) : toSkeleton (obj u) = u := toSkeleton_fromSkeleton_obj _
  have sim (u : (Skeleton C)ˣ) : Simple (obj u) :=
    ((isTensorInvertible_iff_isUnit (obj u)).mpr (by rw [val]; exact u.isUnit)).simple
  let f (u : (Skeleton C)ˣ) : SimpleClass C := .of (obj u)
  apply Finite.of_injective f
  intro u v h
  apply Units.ext
  rw [← val u, ← val v]
  exact toSkeleton_eq_toSkeleton_iff.mpr (SimpleClass.of_eq_iff.mp h)

end CatLib

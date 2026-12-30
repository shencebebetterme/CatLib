/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:35:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Conservative tensor functors reflect tensor invertibility

A single right dual of the source object suffices. The two maps of
the pairing are isomorphisms exactly when their images are.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.ReflectsIsomorphisms]

theorem IsTensorInvertible.of_map_of_pairing {X : C} (Y : C) [ExactPairing X Y]
    (h : IsTensorInvertible (F.obj X)) : IsTensorInvertible X := by
  let := mapExactPairing F X Y
  obtain ⟨a,b⟩ := h.pairing_isIso (F.obj Y)
  change IsIso (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) at a
  change IsIso (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) at b
  rw [isIso_comp_left_iff,isIso_comp_right_iff] at a b
  exact (isTensorInvertible_iff_pairing_isIso X Y).mpr
    ⟨isIso_of_reflects_iso _ F, isIso_of_reflects_iso _ F⟩

theorem isTensorInvertible_iff_map (X : C) [HasRightDual X] :
    IsTensorInvertible X ↔ IsTensorInvertible (F.obj X) :=
  ⟨fun h => h.map F, IsTensorInvertible.of_map_of_pairing F (Xᘁ)⟩

end CatLib

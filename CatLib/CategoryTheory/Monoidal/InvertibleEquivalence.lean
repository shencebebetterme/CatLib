/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:19:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-! # Recognition of tensor inverses under equivalences and reversal

An equivalence lifts a two-sided inverse along its tensorator, and
reversing a tensor product interchanges the two inverse constraints.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.Monoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Two-sided inverses transport across any isomorphism `X ≅ Y`. -/
theorem IsTensorInvertible.of_iso {X Y : C} (h : IsTensorInvertible X) (i : X ≅ Y) :
    IsTensorInvertible Y := by
  obtain ⟨Z,⟨e⟩,⟨f⟩⟩ := h
  exact ⟨Z, ⟨whiskerRightIso i.symm Z ≪≫ e⟩, ⟨whiskerLeftIso Z i.symm ≪≫ f⟩⟩

/-- A monoidal equivalence reflects tensor invertibility. -/
theorem isTensorInvertible_map_iff (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (X : C) :
    IsTensorInvertible (F.obj X) ↔ IsTensorInvertible X := by
  refine ⟨?_, fun h => h.map F⟩
  rintro ⟨Y,⟨e⟩,⟨f⟩⟩
  let Z := F.objPreimage Y
  let i : F.obj Z ≅ Y := F.objObjPreimageIso _
  exact ⟨Z, ⟨F.preimageIso ((μIso F X Z).symm ≪≫
      whiskerLeftIso _ i ≪≫ e ≪≫ εIso F)⟩,
    ⟨F.preimageIso ((μIso F Z X).symm ≪≫
      whiskerRightIso i _ ≪≫ f ≪≫ εIso F)⟩⟩

/-- The same inverse works in `C` and `Cᴹᵒᵖ`. -/
@[simp] theorem isTensorInvertible_mop_iff (X : C) :
    IsTensorInvertible (mop X) ↔ IsTensorInvertible X := by
  constructor
  · rintro ⟨Y,⟨e⟩,⟨f⟩⟩
    exact ⟨Y.unmop, ⟨f.unmop⟩, ⟨e.unmop⟩⟩
  · rintro ⟨Y,⟨e⟩,⟨f⟩⟩
    exact ⟨mop Y, ⟨f.mop⟩, ⟨e.mop⟩⟩

end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:52:39 +08:00
-/
module

public import CatLib.Modular.MugerNondegeneracy
public import CatLib.CategoryTheory.Monoidal.Centralizer.Image

/-! # Detecting the Müger center along a braided equivalence

This combines the two transport arguments of
`Grading.FaithfulDeequivariantization` and `Frobenius.ModularPullback`.
The objectwise comparison only needs a fully faithful additive functor
for the sums of units, and an essentially surjective faithful braided
functor for the center.

Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D)

/-- A faithful braided tensor functor detects trivial monodromy. -/
theorem centralizes_map_iff [BraidedCategory C] [BraidedCategory D]
    [F.Braided] [F.Faithful] (X Y : C) :
    Centralizes (F.obj X) (F.obj Y) ↔ Centralizes X Y :=
  ⟨Centralizes.of_map F, Centralizes.map F⟩

/-- Essential surjectivity lets one test transparency against images of objects. -/
theorem mugerCenter_map_iff [BraidedCategory C] [BraidedCategory D] [F.Braided] [F.Faithful]
    [F.EssSurj] {X : C} {Y : D} (e : F.obj X ≅ Y) :
    braidedCentralizer (⊤ : ObjectProperty D) Y ↔ braidedCentralizer (⊤ : ObjectProperty C) X := by
  constructor
  · intro h Z _
    exact (centralizes_map_iff F X Z).mp
      (((h (F.obj Z) trivial).symm.of_mono_right e.hom).symm)
  · intro h W _
    have c := (centralizes_map_iff F X (F.objPreimage W)).mpr (h _ trivial)
    exact ((c.of_mono_right (F.objObjPreimageIso W).inv).symm.of_mono_right e.inv).symm

variable [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]

theorem isSumOfTensorUnits_map_iso_iff [F.Monoidal] [F.Additive]
    (ff : F.FullyFaithful) {X : C} {Y : D} (e : F.obj X ≅ Y) :
    IsSumOfTensorUnits Y ↔ IsSumOfTensorUnits X := by
  rw [← isSumOfTensorUnits_map_iff F ff X]
  constructor
  · rintro ⟨n,⟨i⟩⟩
    exact ⟨n,⟨e ≪≫ i⟩⟩
  · rintro ⟨n,⟨i⟩⟩
    exact ⟨n,⟨e.symm ≪≫ i⟩⟩

variable [BraidedCategory C] [BraidedCategory D] [F.Braided] [F.Additive] [F.IsEquivalence]

include F in
theorem IsMugerNondegenerate.iff_of_equivalence :
    IsMugerNondegenerate C ↔ IsMugerNondegenerate D := by
  have h {X : C} {Y : D} (e : F.obj X ≅ Y) :
      (braidedCentralizer (⊤ : ObjectProperty D) Y ↔ IsSumOfTensorUnits Y) ↔
        (braidedCentralizer (⊤ : ObjectProperty C) X ↔ IsSumOfTensorUnits X) := by
    rw [mugerCenter_map_iff F e,
      isSumOfTensorUnits_map_iso_iff F (Functor.FullyFaithful.ofFullyFaithful F) e]
  constructor
  · intro a
    funext Y
    exact propext ((h (F.objObjPreimageIso Y)).mpr (iff_of_eq (congrFun a _)))
  · intro a
    funext X
    exact propext ((h (X:=X) (Iso.refl _)).mp (iff_of_eq (congrFun a _)))

include F in
/-- An additive braided equivalence transports triviality of the Müger center. -/
theorem IsMugerNondegenerate.of_equivalence (nd : IsMugerNondegenerate C) :
    IsMugerNondegenerate D :=
  (IsMugerNondegenerate.iff_of_equivalence F).mp nd

end CatLib

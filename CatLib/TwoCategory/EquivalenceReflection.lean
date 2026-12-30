/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:45:08 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.TwoCore
public import CatLib.TwoCategory.EquivalenceLift

/-! # Recognition of equivalence 1-cells through a pseudofunctor

Preservation requires only the pseudofunctor constraints. Reflection
requires equivalences on the hom categories, with no hypothesis on the
essential image of the object map.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
variable {A B : Type*} [Bicategory A] [Bicategory B] (F : A ⥤ᵖ B)
  {a b : A} {f : a ⟶ b}

theorem maps_equivalence (h : Bicategory.IsEquivalence f) :
    Bicategory.IsEquivalence (F.map f) := by
  obtain ⟨g,⟨u⟩,⟨v⟩⟩ := h
  exact (mapEquivalence F (Bicategory.Equivalence.mkOfAdjointifyCounit u v)).isEquivalence

theorem isEquivalence_map_iff (he : ∀ i j, (F.mapFunctor i j).IsEquivalence) :
    Bicategory.IsEquivalence (F.map f) ↔ Bicategory.IsEquivalence f := by
  refine ⟨fun h => ?_,maps_equivalence F⟩
  obtain ⟨e,⟨i⟩⟩ := (isEquivalence_iff_exists_equivalence _).mp h
  obtain ⟨E,⟨j⟩,_⟩ := exists_equivalence_of_map F he (a := a) (b := b) e
  exact Bicategory.IsEquivalence.of_iso
    (nonempty_iso_of_map F he (j ≪≫ i)).some E.isEquivalence

end CatLib.TwoCategory

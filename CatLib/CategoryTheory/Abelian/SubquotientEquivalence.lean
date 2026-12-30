/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:29:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.CategoryTheory.Abelian.DominantComposite

/-! # Transport of subquotients and simple labels

A subquotient presentation uses only a monomorphism and an epimorphism
with a common source. Equivalences preserve and reflect these presentations
without assumptions on exactness or finite length.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
variable {M N : Type*} [Category* M] [Category* N]

namespace IsSubquotientOf

/-- Change both endpoints of a subquotient presentation. -/
theorem of_iso {X Y X' Y' : M} (h : IsSubquotientOf X Y) (i : X ≅ X') (j : Y ≅ Y') :
    IsSubquotientOf X' Y' := by
  obtain ⟨S, f, g, _, _⟩ := h
  exact ⟨S, f ≫ j.hom, g ≫ i.hom, inferInstance, inferInstance⟩

theorem congr {X Y X' Y' : M} (i : X ≅ X') (j : Y ≅ Y') :
    IsSubquotientOf X Y ↔ IsSubquotientOf X' Y' :=
  ⟨fun h => h.of_iso i j, fun h => h.of_iso i.symm j.symm⟩

theorem map_iff (F : M ⥤ N) [F.IsEquivalence] (X Y : M) :
    IsSubquotientOf (F.obj X) (F.obj Y) ↔ IsSubquotientOf X Y := by
  let e := F.asEquivalence
  exact ⟨fun h => (h.map e.inverse).of_iso (e.unitIso.app X).symm (e.unitIso.app Y).symm,
    fun h => h.map F⟩

end IsSubquotientOf

namespace SimpleClass
variable [HasZeroMorphisms M] [HasZeroMorphisms N]

/-- The image of a simple label only depends on the functor up to isomorphism. -/
theorem mapEquivalence_congr {F G : M ⥤ N} [F.IsEquivalence] [G.IsEquivalence]
    (e : F ≅ G) (i : SimpleClass M) : mapEquivalence F i = mapEquivalence G i := by
  let := simple_obj F i.rep
  let := simple_obj G i.rep
  exact of_eq_iff.mpr ⟨e.app i.rep⟩

@[simp] theorem mapEquivalence_id (i : SimpleClass M) : mapEquivalence (𝟭 M) i = i := i.of_rep

theorem mapEquivalence_comp {P : Type*} [Category* P] [HasZeroMorphisms P]
    (F : M ⥤ N) (G : N ⥤ P) [F.IsEquivalence] [G.IsEquivalence] (i : SimpleClass M) :
    mapEquivalence (F ⋙ G) i = mapEquivalence G (mapEquivalence F i) :=
  (map_comp F G (fun X _ => simple_obj F X) (fun Y _ => simple_obj G Y) i).symm

end SimpleClass
end CatLib

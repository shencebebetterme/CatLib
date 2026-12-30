/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:16:41 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Iso
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Transporting unitary isomorphisms

Unitary comparisons can be mapped, reflected or cancelled. For reflection
only faithfulness is needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CatLib.Unitary
variable {C D : Type*} [Category* C] [Category* D] [DaggerCategory C] [DaggerCategory D]

theorem Unitary.map_unitary {F : C ⥤ D} (h : PreservesDagger F)
    {X Y : C} {e : X ≅ Y} (u : IsUnitaryIso e) : IsUnitaryIso (F.mapIso e) := by
  change dagger (F.map e.hom) = F.map e.inv
  rw [← h,u]

namespace IsUnitaryIso

theorem map_iff {F : C ⥤ D} [F.Faithful] (h : PreservesDagger F)
    {X Y : C} (e : X ≅ Y) : IsUnitaryIso (F.mapIso e) ↔ IsUnitaryIso e := by
  refine ⟨fun u => F.map_injective ?_, map_unitary h⟩
  rw [h]
  exact u

theorem preimage {F : D ⥤ C} [F.Full] [F.Faithful]
    (d : PreservesDagger F) {X Y : D} {e : F.obj X ≅ F.obj Y}
    (h : IsUnitaryIso e) : IsUnitaryIso (F.preimageIso e) := by
  apply (map_iff d _).mp
  rwa [show F.mapIso (F.preimageIso e) = e from Iso.ext (F.map_preimage e.hom)]

/-- In a commuting square with three unitary sides the fourth side is unitary. -/
theorem of_square {A B X Y : C} {p : A ≅ B} {q : B ≅ X} {r : X ≅ Y} {s : A ≅ Y}
    (u : IsUnitaryIso p) (v : IsUnitaryIso r) (w : IsUnitaryIso s)
    (comm : p.hom ≫ q.hom ≫ r.hom = s.hom) : IsUnitaryIso q := by
  have eq : q = p.symm ≪≫ s ≪≫ r.symm := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, ← comm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
  rw [eq]
  exact u.symm.trans (w.trans v.symm)

end IsUnitaryIso
end CatLib

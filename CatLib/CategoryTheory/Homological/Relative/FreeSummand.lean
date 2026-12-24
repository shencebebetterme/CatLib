/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:33:16 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CoverSummand

/-! # Relative covers among summands of a free object (FGS 2.14, 5.4–5.5)
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {P Q V : C} {p : P ⟶ V} {q : Q ⟶ V}
open Module

namespace IsRelativeCover

theorem of_iso (h : IsRelativeCover U p) (e : P ≅ Q) (he : e.hom ≫ q = p) :
    IsRelativeCover U q := by
  have hi : e.inv ≫ p = q := by rw [← he, Iso.inv_hom_id_assoc]
  refine ⟨h.projective.of_iso e, ?_, ?_⟩
  · let := h.split
    rw [← hi, U.map_comp]
    infer_instance
  · intro X i mi si
    have s : IsSplitEpi (U.map ((i ≫ e.inv) ≫ p)) := by rw [assoc, hi]; exact si
    have := h.essential (i ≫ e.inv)
    have : Epi i := by
      have : Epi ((i ≫ e.inv) ≫ e.hom) := inferInstance
      simpa only [assoc, Iso.inv_hom_id, comp_id] using this
    exact isIso_of_mono_of_epi _

end IsRelativeCover

variable [Preadditive D] {L : D ⥤ C} (a : L ⊣ U)
  (k : Type*) [Field k] [Linear k C] [Linear k D] [U.Linear k]
  (one : finrank k (U.obj V ⟶ U.obj V) = 1)
  (r : Retract Q (L.obj (U.obj V)))

include one

/-- All morphisms from the summand to the target are multiples of
the restriction of the counit, including on a summand where it vanishes. -/
theorem free_summand_scalar (g : Q ⟶ V) :
    ∃ x : k, x • (r.i ≫ a.counit.app V) = g := by
  obtain ⟨x, hx⟩ := free_hom_scalar a k one (r.r ≫ g)
  exact ⟨x, by rw [← Linear.comp_smul, hx, r.retract_assoc]⟩

/-- A decomposition-free test for a given summand. -/
theorem free_summand_cover_iff (finite : HasFiniteLength (L.obj (U.obj V))) :
    IsRelativeCover U (r.i ≫ a.counit.app V) ↔
      Indecomposable Q ∧ r.i ≫ a.counit.app V ≠ 0 := by
  constructor
  · intro c
    have := c.split
    exact ⟨c.indecomposable a k one (finite.of_mono r.i), split_ne_zero k one⟩
  · rintro ⟨i, n⟩
    have s : IsSplitEpi (U.map (a.counit.app V)) :=
      IsSplitEpi.mk' ⟨a.unit.app (U.obj V), a.right_triangle_components V⟩
    obtain ⟨P, t, c⟩ := exists_cover_retract (Bar.projective_free a _) (a.counit.app V) finite
    obtain ⟨e, he⟩ := c.of_free_summand a k one (finite.of_mono t.i) r i n
    exact c.of_iso e he

end CatLib

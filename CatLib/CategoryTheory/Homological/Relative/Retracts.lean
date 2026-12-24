/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:09:25 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Projective
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Retract

/-! # Relatively projective objects and retracts

The splitting characterization does not need abelian categories
or exactness of the forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D}
  {X Y Z : C}

namespace IsProjectiveRelativeTo

theorem of_retract (h : IsProjectiveRelativeTo U Y) (r : Retract X Y) :
    IsProjectiveRelativeTo U X := by
  intro P Q j hj f
  obtain ⟨g, hg⟩ := h j (r.r ≫ f)
  exact ⟨r.i ≫ g, by rw [assoc, hg, r.retract_assoc]⟩

theorem of_iso (e : X ≅ Y) (h : IsProjectiveRelativeTo U X) :
    IsProjectiveRelativeTo U Y :=
  h.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- FGS Lemma 2.1(1). -/
theorem biprod_iff [HasZeroMorphisms C] [HasBinaryBiproduct X Y] :
    IsProjectiveRelativeTo U (X ⊞ Y) ↔
      IsProjectiveRelativeTo U X ∧ IsProjectiveRelativeTo U Y := by
  constructor
  · intro h
    exact ⟨h.of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩,
      h.of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩⟩
  · rintro ⟨hx, hy⟩ P Q j hj f
    obtain ⟨a, ha⟩ := hx j (biprod.inl ≫ f)
    obtain ⟨b, hb⟩ := hy j (biprod.inr ≫ f)
    refine ⟨biprod.desc a b, ?_⟩
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, ha]
    · rw [biprod.inr_desc_assoc, hb]

variable {L : D ⥤ C} (a : L ⊣ U)

/-- GHS Lemma 2.5 for the comonad of an adjunction. -/
theorem iff_split_counit : IsProjectiveRelativeTo U X ↔ IsSplitEpi (a.counit.app X) := by
  constructor
  · intro h
    let : IsSplitEpi (U.map (a.counit.app X)) :=
      IsSplitEpi.mk' ⟨a.unit.app (U.obj X), a.right_triangle_components X⟩
    obtain ⟨s, hs⟩ := h (a.counit.app X) (𝟙 X)
    exact IsSplitEpi.mk' ⟨s, hs⟩
  · intro h
    exact (Bar.projective_free a (U.obj X)).of_retract
      ⟨section_ (a.counit.app X), _, IsSplitEpi.id _⟩

include a in
/-- FGS Lemma 2.1(2). -/
theorem iff_retract_free : IsProjectiveRelativeTo U X ↔ ∃ Z, Nonempty (Retract X (L.obj Z)) := by
  constructor
  · intro h
    let := (iff_split_counit a).mp h
    exact ⟨U.obj X, ⟨⟨section_ (a.counit.app X), _, IsSplitEpi.id _⟩⟩⟩
  · rintro ⟨Z, ⟨r⟩⟩
    exact (Bar.projective_free a Z).of_retract r

end IsProjectiveRelativeTo

end CatLib

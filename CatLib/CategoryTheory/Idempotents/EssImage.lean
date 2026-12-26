/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract

@[expose] public section
/-! # Subcategories closed under retracts are idempotent complete -/

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- A retract of a value of a fully faithful functor out of an idempotent complete category is a
value. -/
theorem essImage_of_retract [F.Full] [F.Faithful] [IsIdempotentComplete C] {X : C} {Y : D}
    (h : Retract Y (F.obj X)) : F.essImage Y := by
  obtain ⟨Z, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X (F.preimage (h.r ≫ h.i))
    (F.map_injective (by simp))
  have hF : F.map e ≫ F.map i = h.r ≫ h.i := by rw [← F.map_comp, hei, F.map_preimage]
  refine ⟨Z, ⟨F.map i ≫ h.r, h.i ≫ F.map e, ?_, ?_⟩⟩
  · rw [Category.assoc, ← reassoc_of% hF, ← F.map_comp_assoc, hie, ← F.map_comp, hie]
    simp
  · rw [Category.assoc, reassoc_of% hF]
    simp

end CategoryTheory.Functor

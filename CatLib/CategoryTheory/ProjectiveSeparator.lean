/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:43:25 +08:00
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Projective separators from universal arrows

A universal arrow out of a projective separator gives a projective
separator when the comparison is faithful and preserves epimorphisms.
This criterion needs no global left adjoint.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Category

theorem projective_separator_of_universal {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Faithful] [F.PreservesEpimorphisms] {G : D} [Projective G]
    (sep : IsSeparator G) {X : C} (u : G ⟶ F.obj X)
    (h : ∀ Y : C, Function.Bijective (fun g : X ⟶ Y => u ≫ F.map g)) :
    Projective X ∧ IsSeparator X := by
  constructor
  · constructor
    intro E Y f e _
    obtain ⟨p, hp⟩ := Projective.factors (u ≫ F.map f) (F.map e)
    obtain ⟨g, hg⟩ := (h E).surjective p
    refine ⟨g, (h Y).injective ?_⟩
    rw [F.map_comp, ← assoc, show u ≫ F.map g = p from hg, hp]
  · apply (isSeparator_def _).mpr
    intro Y Z f g e
    apply F.map_injective
    apply (isSeparator_def _).mp sep
    intro p
    obtain ⟨q, rfl⟩ := (h Y).surjective p
    simp only [assoc, ← F.map_comp, e]

end CatLib

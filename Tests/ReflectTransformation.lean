/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:35:03 +08:00
-/
import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! Monoidal natural transformations and specified comparisons after postcomposition. -/

open CategoryTheory CategoryTheory.Functor CatLib

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  (F G : A ⥤ B) [F.Monoidal] [G.Monoidal] (J : B ⥤ C) [J.Monoidal] [J.Faithful]

example (τ : F ⟶ G) : (whiskerRight τ J).IsMonoidal ↔ τ.IsMonoidal :=
  ⟨fun _ => isMonoidal_of_whiskerRight J τ, fun _ => inferInstance⟩

variable [J.Full] (i : F ⋙ J ≅ G ⋙ J) [i.hom.IsMonoidal]

example : ∃ e : F ≅ G, e.hom.IsMonoidal := monoidalIso_of_whiskerRight F G J i

example : ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X, J.map (e.hom.app X) = i.hom.app X := by
  obtain ⟨e, ⟨mon, he⟩, _⟩ := existsUnique_monoidalIso_of_whiskerRight J i
  exact ⟨e, mon, fun X => NatTrans.congr_app he X⟩

#print axioms isMonoidal_of_whiskerRight
#print axioms existsUnique_monoidalIso_of_whiskerRight
#print axioms monoidalIso_of_whiskerRight

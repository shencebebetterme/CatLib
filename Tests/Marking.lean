/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:46:54 +08:00
-/
import CatLib.CategoryTheory.Monoidal.Marking

/-! # Lifting tensor markings over an ambient category -/

open CategoryTheory CatLib
variable {B D C : Type*} [Category* B] [Category* D] [Category* C]
    [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory C]
    (F : B ⥤ C) (J : D ⥤ C) [F.Monoidal] [J.Monoidal] [J.Full] [J.Faithful]

example (G : B ⥤ D) (i : G ⋙ J ≅ F) : ∃ _ : G.Monoidal, i.hom.IsMonoidal :=
  exists_monoidal_lift G J i

variable (k : Type*) [Semiring k] [Preadditive B] [Preadditive D] [Preadditive C]
    [Linear k B] [Linear k D] [Linear k C]
    [F.Linear k] [F.Additive] [F.Full] [F.Faithful] [J.Linear k] [J.Additive]

example (h : ∀ Y, F.essImage Y ↔ J.essImage Y) :
    ∃ e : B ≌ D, ∃ _ : e.functor.Additive, ∃ _ : e.functor.Linear k,
      ∃ _ : e.functor.Monoidal, ∃ i : e.functor ⋙ J ≅ F, i.hom.IsMonoidal :=
  exists_marking_factor k F J h

include k in
example (h : F.essImage = J.essImage) :
    ∃ e : B ≌ D, ∃ _ : e.functor.Monoidal, ∃ i : e.functor ⋙ J ≅ F, i.hom.IsMonoidal := by
  obtain ⟨e,_,_,m,i,hi⟩ := exists_marking_factor k F J (fun Y => by rw [h])
  exact ⟨e,m,i,hi⟩

#print axioms CatLib.exists_monoidal_lift
#print axioms CatLib.linear_of_comp_faithful
#print axioms CatLib.exists_marking_factor

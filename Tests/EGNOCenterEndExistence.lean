/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:55:31 +08:00
-/
import CatLib.TensorCategory.Center.EndExistence

/-! EGNO 7.13.8. The central end in separate field, object and morphism universes. -/

open CategoryTheory MonoidalCategory CatLib

universe w u v
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [FiniteMultitensorCategory k C]

example (G : C ⥤ C) :
    ∃ E : C, Nonempty (((tensoringLeft C).op ⋙ yoneda.obj G).RepresentableBy E) :=
  CentralEnd.representable k G

example (V : C) :
    ∃ (E : C) (ev : tensorLeft E ⟶ tensorRight V),
      ∀ (A : C) (t : tensorLeft A ⟶ tensorRight V),
        ∃! f : A ⟶ E, (tensoringLeft C).map f ≫ ev = t := by
  obtain ⟨E, ev, he⟩ := CentralEnd.exists_end k V
  refine ⟨E, ev, fun A t => ?_⟩
  obtain ⟨f, hf⟩ := (he A).surjective t
  exact ⟨f, hf, fun g hg => (he A).injective (hg.trans hf.symm)⟩

#check TensorPresentation.finiteDimensional_natTrans_of_generator
#check CentralEnd.representable
#check CentralEnd.exists_end
#print axioms TensorPresentation.finiteDimensional_natTrans_of_generator
#print axioms CentralEnd.representable
#print axioms CentralEnd.exists_end

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:42:42 +08:00
-/
import CatLib.TwoCategory.TwoVect.Module.Free

/-! # Extension from the line and its universal property -/

open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.TwoVect

noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A : TwoVect.{u,u+1} k}
    (R : TwoVect.Algebra A) (P : R.LeftModules)

example :
    letI := R.monoidal
    (R.regularLeft ⟶ P) ≌ (vect k ⟶ P.space) :=
  R.freeOnVect P

example :
    letI := R.monoidal
    ∀ t : vect k ⟶ P.space, ∃ F : R.regularLeft ⟶ P,
      Nonempty (R.unit ≫ (ModCat.forget R.regularLeft.external P.external).obj F ≅ t) :=
  letI := R.monoidal
  fun t => ⟨(R.extendFromVect P t).1, ⟨(R.extendFromVect P t).2⟩⟩

example :
    letI := R.monoidal
    ∀ F G : R.regularLeft ⟶ P,
      (F ⟶ G) ≃ ((R.restrictUnit P).obj F ⟶ (R.restrictUnit P).obj G) :=
  letI := R.monoidal
  fun _ _ => (R.freeOnVect P).fullyFaithfulFunctor.homEquiv

#print axioms TwoVect.Algebra.atUnit_isEquivalence
#print axioms TwoVect.Algebra.restrictUnit_obj
#print axioms TwoVect.Algebra.freeOnVect
#print axioms TwoVect.Algebra.restrictUnit_postcomp
#print axioms TwoVect.Algebra.extendFromVect

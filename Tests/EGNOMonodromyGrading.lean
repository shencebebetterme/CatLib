/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:43:05 +08:00
-/
import CatLib.FusionCategory.Grading.MonodromyDirect

open CatLib CategoryTheory Limits
open scoped Classical

-- EGNO 8.22.1(iii). Finiteness of the simple classes comes from fusion.
example {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (X : C) (hx : ¬ IsZero X) :
    letI := SimpleClass.fintype k C
    let S := scalarMonodromyClasses (k := k) X
    letI := S.fusionCategory
    letI := Fintype.ofEquiv {i // S.mem i} S.simpleEquiv.symm
    ∃ γ : FusionGrading k S.Category kˣ,
      ∀ r Y, γ.component k _ r Y ↔ ScalarMonodromy r X Y.obj := by
  let := SimpleClass.fintype k C
  exact exists_scalarMonodromyGrading (k := k) X hx

#check CatLib.scalarMonodromyClasses
#check CatLib.scalarMonodromyGrading
#check CatLib.scalarMonodromyGrading_spec
#check CatLib.scalarMonodromyGrading_component
#print axioms CatLib.scalarMonodromyGrading_component
#print axioms CatLib.scalarMonodromyClasses
#print axioms CatLib.scalarMonodromyGrading
#print axioms CatLib.scalarMonodromyGrading_spec
#print axioms CatLib.exists_scalarMonodromyGrading
#print axioms CatLib.exists_scalarMonodromyGrading_iff

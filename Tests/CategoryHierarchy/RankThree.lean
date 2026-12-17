/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 09:12:03 +08:00
-/
import CatLib.Models.RankThree.UnitaryRealizations
import CatLib.TensorCategory.Unitary.SimpleStandardSolution

noncomputable section

open CategoryTheory CatLib CatLib.RankThree

assert_not_exists CatLib.RankTwo.classification CatLib.RankThree.grothendieck_ring_classification

variable (a : Model)

example : UFC (UnitaryCategory a) := inferInstance
example : (unitaryEquivalence a).functor.Monoidal := inferInstance
example : (unitaryEquivalence a).functor.Linear ℂ := inferInstance
example {X Y : UnitaryCategory a} (f : X ⟶ Y) : Y ⟶ X := CatLib.dagger f

example (X : UnitaryCategory a) [Simple X] :
    ∃ p : ExactPairing X (Xᘁ : UnitaryCategory a), DualitySolution.IsStandard p :=
  DualitySolution.exists_standard X

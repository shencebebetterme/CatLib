/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 19:58:39 +08:00
-/
import CatLib.Classification.RankThree.Consequences
import Mathlib.NumberTheory.Real.Irrational

open CategoryTheory CatLib CatLib.RankThree

theorem multiplicityFree_of_rational_dimension
    {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 3)
    (q : ℚ) (dim : fusionGlobalFPDim (C := C) ℂ = q)
    (X Y Z : SimpleClass C) : fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 1 := by
  by_contra h
  have bound := fusionMultiplicity_le_two rank X Y Z
  have e6 := (exists_multiplicity_two_iff rank).mp ⟨X, Y, Z, by omega⟩
  have sharp := (category_sharp_global_dimension rank).2.mpr e6
  have irr : Irrational (Real.sqrt 3) := by
    simpa using (Nat.prime_three.irrational_sqrt)
  exact irr ⟨(q - 6) / 2, by push_cast; linarith⟩

#print axioms multiplicityFree_of_rational_dimension

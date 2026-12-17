/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:34:52 +08:00
-/
import CatLib.CategoryTheory.Abelian.LoewyLength

open CategoryTheory CatLib

variable {C : Type*} [Category* C] [Abelian C]

example (finite : ∀ X : C, HasFiniteLength X) (X : C) : ∃ n, IsSocleLayer X n ⊤ :=
  exists_socleLayer_top_of_finiteLength finite X

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
include k

example (X : C) : IsSocleLayer X (loewyLength k X) ⊤ := loewyLength_spec k X

example {X : C} {n : ℕ} (h : IsSocleLayer X n ⊤) : loewyLength k X ≤ n :=
  loewyLength_le k h

example {X : C} (ss : IsFiniteSemisimple X) : loewyLength k X ≤ 1 :=
  (mem_coradicalFiltration_iff_loewyLength_le k X 0).mp ss.mem_coradical_zero

#print axioms IsSocle.isZero_iff
#print axioms IsSocle.eq_top_of_pullback_le
#print axioms exists_socleLayer_top_of_finiteLength
#print axioms exists_socleLayer_top
#print axioms loewyLength
#print axioms loewyLength_spec
#print axioms loewyLength_le
#print axioms mem_coradicalFiltration_iff_loewyLength_le

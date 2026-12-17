/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:23:14 +08:00
-/
import CatLib.HopfAlgebra.Generation.Length

/-! Regression tests for the coefficient criterion in EGNO 5.11.9. -/

open CatLib CatLib.finiteRational CatLib.FiniteRightComodule
open scoped ModuleCat
universe u v
variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
local notation "E" => WithConv.linearEquiv k (C →ₗ[k] k)

example (X : FiniteRightComodule k C) (s : ObjectCompositionSeries X)
    {n : ℕ} (h : s.length = n + 1) :
    coefficientSpace E X ≤ coalgebraCoradicalFiltration k C n :=
  coefficientSpace_le_coradical s h

example (hp : IsPointedCoalgebra k C) (X : FiniteRightComodule k C) :
    (∃ s : ObjectCompositionSeries X, s.length = 2) ↔ Module.finrank k X.obj = 2 :=
  exists_length_iff_finrank hp X 2

example (hp : IsPointedCoalgebra k C) :
    (⨆ X : {X : FiniteRightComodule k C // ∃ s : ObjectCompositionSeries X, s.length = 2},
      coefficientSpace E X.val) = TaftWilson.firstSpan k C :=
  iSup_length_two_coefficients_eq_firstSpan hp

example (hp : IsPointedCoalgebra k C) :
    (⨆ X : {X : FiniteRightComodule k C // ∃ s : ObjectCompositionSeries X, s.length = 2},
      coefficientSpace E X.val) = coalgebraCoradicalFiltration k C 1 :=
  iSup_length_two_coefficients_eq_coradical hp

#print axioms CatLib.finiteRational.isSimpleModule_of_simple
#print axioms CatLib.finiteRational.jacobson_pow_annihilates
#print axioms CatLib.FiniteRightComodule.coefficientSpace_le_coradical
#print axioms CatLib.FiniteRightComodule.length_eq_finrank
#print axioms CatLib.FiniteRightComodule.exists_length_iff_finrank
#print axioms CatLib.RightCoaction.mem_coefficientSpace_congr
#print axioms CatLib.FiniteRightComodule.exists_plane_coefficients
#print axioms CatLib.FiniteRightComodule.iSup_length_two_coefficients_eq_firstSpan
#print axioms CatLib.FiniteRightComodule.iSup_length_two_coefficients_eq_coradical

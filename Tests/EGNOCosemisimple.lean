/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:18:25 +08:00
-/
import CatLib.HopfAlgebra.Cosemisimple

/-! EGNO 1.13.5 for arbitrary coalgebras and independent universe levels. -/

open CatLib

universe u v w

variable (k : Type w) [Field k] (C : Type v)
  [AddCommGroup C] [Module k C] [Coalgebra k C]

example : IsCosemisimpleCoalgebra k C ↔
    coalgebraCoradicalFiltration k C 0 = coalgebraCoradicalFiltration k C 1 :=
  cosemisimple_iff_coradical_eq k C

example : IsCosemisimpleCoalgebra k C ↔ Ring.jacobson (WithConv (C →ₗ[k] k)) = ⊥ :=
  cosemisimple_iff_jacobson_eq_bot k C

example (h : IsCosemisimpleCoalgebra k C) (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : RightCoaction k C V) (W : Submodule k V)
    (hw : ρ.IsStable k W) : ∃ U : Submodule k V, ρ.IsStable k U ∧ IsCompl W U :=
  h.stable_complement ρ W hw

#print axioms CatLib.RightCoaction.dualModule
#print axioms CatLib.RightCoaction.dualModule_tower
#print axioms CatLib.Coradical.eval_smul
#print axioms CatLib.Coradical.mem_succ_iff
#print axioms CatLib.coalgebraCoradical_zero_eq_top
#print axioms CatLib.coalgebraCoradical_eq_iff_jacobson
#print axioms CatLib.Coradical.exists_simple_vector
#print axioms CatLib.Coradical.mem_jacobson_of_vanishes_on_simples
#print axioms CatLib.Coradical.regular_semisimple_of_jacobson_eq_bot
#print axioms CatLib.RightCoaction.isStable_iff_contract
#print axioms CatLib.RightCoaction.isStable_congr_iff
#print axioms CatLib.RightCoaction.coefficient_one
#print axioms CatLib.RightCoaction.semisimple_of_regular
#print axioms CatLib.RightCoaction.isStable_iff_submodule
#print axioms CatLib.RightCoaction.semisimple_iff_stable_complement
#print axioms CatLib.IsCosemisimpleCoalgebra.stable_complement
#print axioms CatLib.IsCosemisimpleCoalgebra.semisimple_module
#print axioms CatLib.Coradical.rational_quotient
#print axioms CatLib.IsCosemisimpleCoalgebra.jacobson_eq_bot
#print axioms CatLib.cosemisimple_iff_jacobson_eq_bot
#print axioms CatLib.cosemisimple_iff_coradical_eq

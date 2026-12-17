/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:17:16 +08:00
-/
import CatLib.HopfAlgebra.WeightDecomposition

/-! No finite-dimensionality or characteristic restriction in the block splitting. -/

open CatLib
open scoped Classical

variable (k H : Type*) [Field k] [AddCommGroup H] [Module k H]
  [Coalgebra k H] [Coalgebra.IsCocomm k H]

example : iSupIndep (fun g : GroupLike k H => weightSpace g) :=
  iSupIndep_weightSpace k H

example [IsAlgClosed k] : DirectSum.IsInternal (fun g : GroupLike k H => weightSpace g) :=
  weightSpace_isInternal k H

#check mem_weightIdeal
#check mem_weightSpace
#check mem_weightSpace_smul
#check smul_mem_weightSpace
#check groupLike_mem_weightSpace
#check weightSpace_le_maxGenEigenspace
#check exists_groupLike_of_character
#check exists_weightIdeal_comap
#check exists_iInf_pow_le_evaluationIdeal
#check iSupIndep_weightSpace
#check iSup_weightSpace_eq_top
#check weightSpace_isInternal

#print axioms mem_weightSpace
#print axioms groupLike_mem_weightSpace
#print axioms weightSpace_le_maxGenEigenspace
#print axioms exists_groupLike_of_character
#print axioms exists_weightIdeal_comap
#print axioms exists_iInf_pow_le_evaluationIdeal
#print axioms iSupIndep_weightSpace
#print axioms iSup_weightSpace_eq_top
#print axioms weightSpace_isInternal

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:26:54 +08:00
-/
import CatLib.TensorCategory.Module.Reachability

open CatLib

#check ObjectCompositionSeries.isSubquotientOf_of_mem_factors
#check ObjectCompositionSeries.mem_factors_iff_isSubquotientOf
#check IsSubquotientOf.exists_translate_epi
#check ActionReachable.exists_translate_epi
#check ActionReachable.refl
#check ActionReachable.symm
#check ActionReachable.trans
#check actionOrbitSetoid

#print axioms CatLib.ObjectCompositionSeries.mem_factors_iff_isSubquotientOf
#print axioms CatLib.IsSubquotientOf.exists_translate_epi
#print axioms CatLib.ActionReachable.symm
#print axioms CatLib.actionOrbitSetoid

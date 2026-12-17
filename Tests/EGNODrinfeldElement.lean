/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:36:20 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.Drinfeld
import CatLib.HopfAlgebra.Quantum.DrinfeldGrouplike

open CatLib QuasitriangularStructure HopfAlgebra
open scoped TensorProduct

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
variable (q : QuasitriangularStructure k H)

example : IsGroupLikeElem k q.drinfeldG.val := q.drinfeldG_groupLike

example (x : H) : (antipode k)^[4] x = q.drinfeldG.inv * x * q.drinfeldG.val :=
  q.antipode_fourth x

#print axioms yangBaxter
#print axioms antipode_first_R
#print axioms inverse_last_R
#print axioms FiniteModuleRep.drinfeldIso_apply
#print axioms drinfeldUnit_inv_val
#print axioms antipode_sq_conjugate
#print axioms delta_drinfeld
#print axioms centralDrinfeldUnit_commutes
#print axioms antipode_fourth
#print axioms drinfeldG_groupLike

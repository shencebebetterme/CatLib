/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:03:07 +08:00
-/
module

public import CatLib.OperatorAlgebra

/-! # Subfactors

A finite basis computes the analytic index. For indices below four
the converse to the index restriction follows from the two-row
specialization of the Hecke tower.
-/

#check CatLib.Subfactor.finiteIndex_iff_nonempty_basis
#check CatLib.Subfactor.Basis.jonesIndex_eq_index
#check CatLib.Subfactor.jonesIndex_mul
#check CatLib.Subfactor.jonesIndex_eq_one_iff
#check VonNeumannAlgebra.jonesIndex_eq_four_mul_cos_sq_of_lt_four
#check VonNeumannAlgebra.exists_hyperfinite_discrete_index
#check CatLib.HeckeAlgebra.Wenzl.exists_gns_subfactor

-- Index values, conditional expectations and the tower
#check VonNeumannAlgebra.jonesIndex_values
#check VonNeumannAlgebra.exists_nonintegral_jonesIndex
#check CatLib.Subfactor.kosakiIndex_eq_jonesIndex
#check CatLib.Subfactor.kosakiIndex_comp
#check CatLib.Subfactor.kosakiIndex_eq_one_iff
#check CatLib.Subfactor.temperleyLieb_jones_relations

-- Relative commutants in a Jones tower
#check CatLib.Subfactor.IsJonesTower.relativeCommutant_bound
#check CatLib.Subfactor.IsJonesTower.finite_relativeCommutant

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:28:23 +08:00
-/
import CatLib.FusionCategory.Equivariant.Saturation

/-! # Equivariant fusion subcategories

César Galindo and Corey Jones, [arXiv:2111.09116v2](https://arxiv.org/abs/2111.09116v2).
-/

open CatLib.EquivariantObject

-- Theorem 4.8, recovery from restricted intertwiners.
#print axioms conjugateCarrier_mul
#print axioms conjugateCarrier_one
#print axioms carrierKernel
#print axioms carrierKernel_normal
#print axioms carrierKernel_antitone
#print axioms mem_carrierKernel_iff
#print axioms carrierSum
#print axioms exists_moved_vector
#print axioms exists_separating_coefficient
#print axioms VanishesOn.mul_coeff
#print axioms VanishesOn.prune
#print axioms VanishesOn.kernel
#print axioms simple_mem_of_fixed
#print axioms mem_iff_fixed_embedding

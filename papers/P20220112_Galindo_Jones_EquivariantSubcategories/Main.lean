/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:28:20 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Saturation

/-! # Equivariant fusion subcategories

César Galindo and Corey Jones, [arXiv:2111.09116v2](https://arxiv.org/abs/2111.09116v2).
-/

open CatLib.EquivariantObject

-- Theorem 4.8, recovery from restricted intertwiners.
#check conjugateCarrier_mul
#check conjugateCarrier_one
#check carrierKernel
#check carrierKernel_normal
#check carrierKernel_antitone
#check mem_carrierKernel_iff
#check carrierSum
#check exists_moved_vector
#check exists_separating_coefficient
#check VanishesOn.mul_coeff
#check VanishesOn.prune
#check VanishesOn.kernel
#check simple_mem_of_fixed
#check mem_iff_fixed_embedding

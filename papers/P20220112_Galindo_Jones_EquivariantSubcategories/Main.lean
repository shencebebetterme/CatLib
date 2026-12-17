/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:28:20 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Dimension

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

-- Theorem 4.8, construction of the triple.
#check carrierImage_tensor
#check carrierImage_invariant
#check carrierImage.descend_comp
#check carrierImage.descend_natural
#check carrierImage.descend_iso
#check carrierImage.descend_mul
#check carrierImage.descend_equivariant
#check carrierImage.descend_tensor
#check Triple
#check recover
#check objects_recover

-- Theorem 4.8, recovery of the data and the bijection. Corollary 4.9(2).
#check Triple.objects_tensorSubcategory
#check Triple.difference_mul
#check Triple.difference_conj
#check Triple.traceMap_difference
#check Triple.traceMap_factors
#check Triple.traceMap_identity
#check Triple.traceMap_block
#check Triple.carrierImage_objects
#check Triple.carrierKernel_objects
#check Triple.objects_injective
#check fusionSubcategoryEquiv
#check Triple.objects_le_iff

-- Corollary 4.9(1).
#check CatLib.homTrace_cyclic
#check CatLib.homTrace_biproduct
#check Triple.traceMap_image
#check Triple.difference_off
#check Triple.comp_traceMap
#check Triple.hom_finrank_image
#check Triple.trace_induced
#check Triple.finrank_carrier_image
#check Triple.fpDim_induced
#check Triple.fpDim_image
#check Triple.fpDim_restricted
#check Triple.fpDim_objects

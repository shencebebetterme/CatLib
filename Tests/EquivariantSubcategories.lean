/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:28:23 +08:00
-/
import CatLib.FusionCategory.Equivariant.Classification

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

-- Theorem 4.8, construction of the triple.
#print axioms carrierImage_tensor
#print axioms carrierImage_invariant
#print axioms carrierImage.descend_comp
#print axioms carrierImage.descend_natural
#print axioms carrierImage.descend_iso
#print axioms carrierImage.descend_mul
#print axioms carrierImage.descend_equivariant
#print axioms carrierImage.descend_tensor
#print axioms Triple
#print axioms recover
#print axioms objects_recover

-- Theorem 4.8, recovery of the data and the bijection. Corollary 4.9(2).
#print axioms Triple.objects_tensorSubcategory
#print axioms Triple.difference_mul
#print axioms Triple.difference_conj
#print axioms Triple.traceMap_difference
#print axioms Triple.traceMap_factors
#print axioms Triple.traceMap_identity
#print axioms Triple.traceMap_block
#print axioms Triple.carrierImage_objects
#print axioms Triple.carrierKernel_objects
#print axioms Triple.objects_injective
#print axioms fusionSubcategoryEquiv
#print axioms Triple.objects_le_iff

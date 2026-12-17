/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:48:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GeneratorIndex

/-! # On an analogue of a Brauer theorem for fusion categories

Sebastian Burciu, [arXiv:1503.04601v1](https://arxiv.org/abs/1503.04601v1).
See the [coverage guide](README.md) for the scope of Theorem 3.9.
-/

open CatLib

-- Definition 3.7 and Theorem 3.9.
#check HasTrivialCharacterKernel
#check exists_nonzero_moment_of_isolated
#check BasedRingData.exists_power_of_trivial_kernel_table
#check BasedRingData.exists_power_of_trivial_kernel
#check tensorPower_coeff_iff
#check HasTrivialCharacterKernel.simple_power
#check HasTrivialCharacterKernel.embeds_sum
#check HasTrivialCharacterKernel.tensorGenerator

-- Proposition 3.14 and the spectral index in Section 4.
#check isTensorGenerator_iff_powerGenerates
#check IsTensorGenerator.trivialKernel
#check trivialKernel_iff_tensorGenerator
#check PositiveBasis.mem_leftSpectrum_iff
#check BasedRingData.eigenfunctional_on_power
#check BasedRingData.peripheral_iff_pow_eq_one
#check BasedRingData.imprimitivityIndex_eq_orderOf
#check BasedRingData.modEq_of_common_constituent
#check IsTensorGenerator.power_modEq
#check IsTensorGenerator.index_eq_universalCard
#check IsTensorGenerator.indexEquiv
#check IsTensorGenerator.indexEquiv_one
#check IsTensorGenerator.index_dvd_order

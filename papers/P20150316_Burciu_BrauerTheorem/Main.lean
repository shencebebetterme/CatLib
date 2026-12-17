/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:48:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.BrauerCriterion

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

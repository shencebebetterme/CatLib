/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:01:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius

/-! # Frobenius divisibility, local masses and index spectra -/

open CatLib CatLib.Frobenius

/-! ## General divisibility

The GLN build proves the inputs to the following reductions and exports
`CatLib.Frobenius.Gln.theorem11_intrinsic`. See
[the proof guide](../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/WeightedProof.md).
-/

#check Growth.divisibility
#check Growth.pure_braids
#check Growth.uniform_lattices

-- The reference reduction takes four explicit geometric inputs. The braided and pointed
-- cases in results.ArithmeticOfDimensions are independent of these inputs.
#check Palcoux.proposition41_of_references
#check Palcoux.central_bounds_of_references
#check Palcoux.divisibility_of_references
#check Palcoux.theorem11_full_of_references

-- Compare the strong Frobenius and module trace hypotheses on a simple block.
#check Local.theorem1_4_fp
#check Local.theorem1_4_pseudoUnitary
#check LocalTrace.theorem1_4
#check LocalChain.local_divisibility_braided

/-! ## Decomposition and small indices -/

-- Decompose the categorical index into contributions and bound the number of components.
#check Local.categoricalContribution_factor
#check Local.categoricalIndex_eq_component_sum
#check Local.component_count_bound
#check Local.fpIndex_eq_count_iff

-- Exactly seven FP indices occur up to five. The two nonintegral values are realized
-- by the Fibonacci and even E₆ examples.
#check Local.IsSubcategoryIndex
#check Local.fibonacci_index
#check Local.evenE6_index
#check Local.corollary10_9_fp_iff

/-! ## Indices of connected Frobenius algebras -/

-- Below four the dimension ratio lies in the discrete Jones spectrum.
#check RestrictionIndex.spectrum
#check theorem12_1
#check frobenius_index_mem

-- Index values are well ordered. The closure of any subset is countable and nowhere dense.
#check normalizedMass_sum_mem
#check indexValues_isWF
#check corollary12_2

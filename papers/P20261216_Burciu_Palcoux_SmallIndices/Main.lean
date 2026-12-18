/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:46:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallIndices

/-! # Small indices and conjugacy classes in fusion categories

[Burciu and Palcoux, v1](https://hexagonmath.org/2612.02929v1) · [Scope](README.md)

This reader covers the restriction and index results carried over from
2612.01644v3, with their existing declaration names. The classification
of conjugacy classes in §§7–11 is outside this part of the formalization.
-/

public section
namespace CatLib.Frobenius

/-! ## §§2–3. Restricted supports, components and normalized masses -/

#check LocalBlock.restricted_transport_of_column
#check Local.proposition10_1
#check Local.right_coset
#check IndexSpectrum.of_gram
#check IndexSpectrum.jones
#check Local.projected_isMonHom
#check Local.induction_on_free
#check Local.induced_generator
#check Linking.Induction.carrier_iff
#check Linking.Induction.restriction_equivalence
#check Linking.Induction.proposition10_3
#check Local.proposition10_3
#check Linking.Induction.corollary10_4
#check Local.corollary10_4
#check Local.corollary10_4_sum
#check Local.componentMass_eq_one
#check Local.component_count_bound
#check Local.fpIndex_lt_count_succ_iff
#check Local.fpIndex_eq_count_iff

/-! ## §4. Double cosets and the intersection formula -/

#check Local.doubleCoset_indices
#check Local.corollary10_6
#check Local.categoricalContribution_factor
#check Local.categoricalIndex_eq_component_sum
#check Local.corollary10_6_fp
#check verlindeFundamentals
#check Local.corollary10_6_realization
#check Local.corollary10_7_mass
#check Local.corollary10_7_intersection
#check Local.corollary10_7_dNumber

#check doubleCoset_product_index

/-! ## §5. Small masses and subcategory indices -/

#check Local.fpIndex_sub_one_mem
#check IndexDivisors.exceptional
#check LocalBlock.small_end
#check Linking.proposition10_8
#check Local.proposition10_8
#check Local.proposition10_8_doubleCoset
#check Local.corollary10_9_categorical
#check Local.corollary10_9_fp
#check Local.corollary10_9_fp_iff

/-! ## §6. Algebra inclusions and well-ordering -/

#check simple_regular_of_connected_frobenius
#check frobenius_of_simple_regular
#check RestrictionIndex.spectrum
#check theorem12_1
#check realizedOverUnit_of_simple
#check theorem12_1_realization
#check normalizedMass_sum_mem
#check frobenius_index_mem
#check CyclotomicMean.bounded_length
#check cyclotomicHouseWellOrdering
#check indexValues_isWF
#check corollary12_2
#check index_of_semisimple_regular

/-! ## §12. Individual squared norms, conditional on divisibility -/

#check Linking.Induction.equation10_6
#check Linking.Induction.equation10_6_integral
#check Local.corollary10_7_simple
#check Local.corollary10_7_simple_of_references

end CatLib.Frobenius

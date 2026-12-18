/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:44:49 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Equivalence

/-! # Turaev and Vainerman, The Tambara-Yamagami categories and 3-manifold invariants -/

open CatLib CatLib.Bicharacter CatLib.TambaraYamagami.Lens

-- §1. Center families, twist powers and lens surgery.
#check CenterData
#check CenterData.sum
#check ordinary_eq
#check square
#check CatLib.TambaraYamagami.Lens.spectrum
#check twist_odd
#check twist_even
#check Presentation
#check Presentation.odd_formula
#check Presentation.even_formula

-- §2. Refinements, Gauss sums and the sign.
#check exists_refinement
#check Refines.pow_odd
#check Refines.pow_twice
#check Refines.norm
#check Bicharacter.parameters
#check shift_bijective
#check shift_sum
#check norm_sum
#check Refines.norm_gauss
#check square_unit
#check spectrum_eq
#check spectrum_conj
#check spectrum_norm
#check spectrum_one
#check torsion_mul
#check Agree.card
#check Agree.killed_eq
#check Agree.two
#check Agree.sign_of_odd_torsion
#check Agree.sign_of_odd_divisor
#check Agree.exceptional
#check Agree.sign

-- §3. An alternate proof using the odd-order distribution of diagonal values.
#check mass_eq
#check count_eq
#check value_match
#check norm_moment
#check moment_ne_zero
#check kills_of_diagonal
#check matching_line
#check splitting
#check pairing_split
#check perp_nondegenerate
#check moment_split
#check odd_classification
#check fiber_parity
#check phase_eq
#check scaled_classification
#check torsionSplit
#check component_nondegenerate
#check adapted_refinement
#check CatLib.TambaraYamagami.Lens.extract
#check component
#check Agree.odd_hall
#check mem_primary
#check Agree.odd_primary
#check Agree.odd_order
#check Agree.equivalence

-- Theorem 0.1 and Corollary 0.2 with the two external inputs of §1.
#check Presentation.reconstruction
#check Presentation.odd_order
#check Presentation.equivalence

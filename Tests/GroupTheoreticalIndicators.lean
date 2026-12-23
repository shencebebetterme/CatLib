/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:24:21 +08:00
-/
module

import CatLib.FusionCategory.Pointed.Indicators.StabilizerOrbits
import CatLib.FusionCategory.Pointed.Indicators.Parity
import CatLib.FusionCategory.Pointed.Indicators.Adaptation
import CatLib.FusionCategory.Pointed.Indicators.CyclicFailure

/-! # Schauenburg, A Higher Frobenius-Schur Indicator Formula for Group-Theoretical Fusion Categories -/

open CatLib CatLib.GroupIndicator

-- §§2–3. Integer powers, twisted transport and center traces.
#print axioms factor
#print axioms factor_succ
#print axioms factor_mul
#print axioms factor_coboundary
#print axioms theta_zpow
#print axioms factor_add
#print axioms factor_conjugate
#print axioms regular
#print axioms flux_regular
#print axioms GroupIndicator.multiplicity
#print axioms flux_decomposition
#print axioms regular_sum
#print axioms twist_power
#print axioms shift_character
#print axioms twisted_regular_sum
#print axioms inverse_regular_sum
#print axioms FusionCenter.morita_rotation
#print axioms FusionCenter.translationIso
#print axioms FusionCenter.translation.restrict_injective
#print axioms FusionCenter.translation.range_restrict

-- §4. Multiplicity, the homogeneous sum and its reduction to one coset.
#print axioms GroupIndicator.transport
#print axioms left_transport
#print axioms transport_comp
#print axioms SubgroupMaps.central_iff
#print axioms SubgroupMaps.average_isProj
#print axioms SubgroupMaps.trace_act
#print axioms SubgroupMaps.multiplicity
#print axioms morita_multiplicity
#print axioms subgroup_pairing
#print axioms GroupIndicator.term
#print axioms degree_sum
#print axioms subgroup_indicator
#print axioms term_invariant
#print axioms coset_average
#print axioms simple_indicator
#print axioms weightedTerm
#print axioms Formula
#print axioms adapted

-- §5. The action on M_g, arbitrary cochains and the corrected Corollary 5.3.
#print axioms stabilizerAction
#print axioms GroupIndicator.beta
#print axioms action_mul
#print axioms beta_cocycle
#print axioms GroupIndicator.character
#print axioms correction
#print axioms inverseCharacter_eq
#print axioms term_weight
#print axioms direct
#print axioms correction_gauge
#print axioms gauged
#print axioms stabilizer_iff
#print axioms orbit_formula
#print axioms correction_trivial
#print axioms trivial_cochain

-- §6. The corrected twisted-double formula and index-two inflation.
#print axioms TwistedGradedVec.inverse_tensor
#print axioms modular_pairing
#print axioms hom_product
#print axioms doubleTerm
#print axioms double_sum
#print axioms term_conjugate
#print axioms orbit_sum
#print axioms leftCharacter
#print axioms base_character
#print axioms doubleValue
#print axioms double_indicator
#print axioms double_label
#print axioms ProjectiveIrrep.Gauge.equiv
#print axioms Parity.sign_eq
#print axioms Parity.cocycle
#print axioms Parity.multiplier
#print axioms Parity.correction
#print axioms Parity.ratio_eq
#print axioms Parity.labels
#print axioms Parity.character
#print axioms Parity.value
#print axioms Parity.parity

-- Proposition 2.5 and Theorem 5.1 starting with the original subgroup data.
#print axioms IsSubgroupAlgebraCochain.adaptation
#print axioms IsSubgroupAlgebraCochain.adapted_gauge
#print axioms GradedVec.SubgroupAlgebra.gauge_algebra
#print axioms Bimodule.lift_actions
#print axioms Bimodule.map_equivalence_of_surjective
#print axioms Bimodule.lift_equivalence
#print axioms GroupIndicator.gauge_equivalence
#print axioms GroupIndicator.adaptation_equivalence
#print axioms GroupIndicator.exists_gauged

-- Proposition 5.2, including the discrepancy between the two multipliers in (5.8).
#print axioms GroupIndicator.Agree.equivalence
#print axioms GroupIndicator.Inflation.cocycle
#print axioms GroupIndicator.Inflation.normalized
#print axioms GroupIndicator.Inflation.agree
#print axioms GroupIndicator.Inflation.degree
#print axioms GroupIndicator.Inflation.character
#print axioms GroupIndicator.Inflation.factor_pull
#print axioms GroupIndicator.Inflation.term_pull
#print axioms GroupIndicator.Inflation.term_zero
#print axioms GroupIndicator.Inflation.comparison
#print axioms GroupIndicator.Cyclic.kappa
#print axioms GroupIndicator.Cyclic.cocycle
#print axioms GroupIndicator.Cyclic.normalized
#print axioms GroupIndicator.Cyclic.factor_kappa
#print axioms GroupIndicator.Cyclic.order
#print axioms GroupIndicator.Cyclic.order_rep
#print axioms GroupIndicator.Cyclic.factor_period
#print axioms GroupIndicator.Cyclic.root_pow
#print axioms GroupIndicator.Cyclic.twist_cocycle
#print axioms GroupIndicator.Cyclic.twist_factor
#print axioms GroupIndicator.Cyclic.cyclic_inflation
#print axioms GroupIndicator.Cyclic.printed_multiplier_failure
#print axioms GroupIndicator.Cyclic.character_one
#print axioms GroupIndicator.Cyclic.sum_ne_zero
#print axioms GroupIndicator.Cyclic.printed_indicator_failure

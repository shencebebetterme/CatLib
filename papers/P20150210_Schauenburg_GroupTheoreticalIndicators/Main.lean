/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:24:21 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.StabilizerOrbits
public import CatLib.FusionCategory.Pointed.Indicators.Parity
public import CatLib.FusionCategory.Pointed.Indicators.Adaptation
public import CatLib.FusionCategory.Pointed.Indicators.CyclicFailure

/-! # Schauenburg, A Higher Frobenius-Schur Indicator Formula for Group-Theoretical Fusion Categories -/

open CatLib CatLib.GroupIndicator

-- §§2–3. Integer powers, twisted transport and center traces.
#check factor
#check factor_succ
#check factor_mul
#check factor_coboundary
#check theta_zpow
#check factor_add
#check factor_conjugate
#check regular
#check flux_regular
#check GroupIndicator.multiplicity
#check flux_decomposition
#check regular_sum
#check twist_power
#check shift_character
#check twisted_regular_sum
#check inverse_regular_sum
#check FusionCenter.morita_rotation
#check FusionCenter.translationIso
#check FusionCenter.translation.restrict_injective
#check FusionCenter.translation.range_restrict

-- §4. Multiplicity, the homogeneous sum and its reduction to one coset.
#check GroupIndicator.transport
#check left_transport
#check transport_comp
#check SubgroupMaps.central_iff
#check SubgroupMaps.average_isProj
#check SubgroupMaps.trace_act
#check SubgroupMaps.multiplicity
#check morita_multiplicity
#check subgroup_pairing
#check GroupIndicator.term
#check degree_sum
#check subgroup_indicator
#check term_invariant
#check coset_average
#check simple_indicator
#check weightedTerm
#check Formula
#check adapted

-- §5. The action on M_g, arbitrary cochains and the corrected Corollary 5.3.
#check stabilizerAction
#check GroupIndicator.beta
#check action_mul
#check beta_cocycle
#check GroupIndicator.character
#check correction
#check inverseCharacter_eq
#check term_weight
#check direct
#check correction_gauge
#check gauged
#check stabilizer_iff
#check orbit_formula
#check correction_trivial
#check trivial_cochain

-- §6. The corrected twisted-double formula and index-two inflation.
#check TwistedGradedVec.inverse_tensor
#check modular_pairing
#check hom_product
#check doubleTerm
#check double_sum
#check term_conjugate
#check orbit_sum
#check leftCharacter
#check base_character
#check doubleValue
#check double_indicator
#check double_label
#check ProjectiveIrrep.Gauge.equiv
#check Parity.sign_eq
#check Parity.cocycle
#check Parity.multiplier
#check Parity.correction
#check Parity.ratio_eq
#check Parity.labels
#check Parity.character
#check Parity.value
#check Parity.parity

-- Proposition 2.5 and Theorem 5.1 starting with the original subgroup data.
#check IsSubgroupAlgebraCochain.adaptation
#check IsSubgroupAlgebraCochain.adapted_gauge
#check GradedVec.SubgroupAlgebra.gauge_algebra
#check Bimodule.lift_actions
#check Bimodule.map_equivalence_of_surjective
#check Bimodule.lift_equivalence
#check GroupIndicator.gauge_equivalence
#check GroupIndicator.adaptation_equivalence
#check GroupIndicator.exists_gauged

-- Proposition 5.2, including the discrepancy between the two multipliers in (5.8).
#check GroupIndicator.Agree.equivalence
#check GroupIndicator.Inflation.cocycle
#check GroupIndicator.Inflation.normalized
#check GroupIndicator.Inflation.agree
#check GroupIndicator.Inflation.degree
#check GroupIndicator.Inflation.character
#check GroupIndicator.Inflation.factor_pull
#check GroupIndicator.Inflation.term_pull
#check GroupIndicator.Inflation.term_zero
#check GroupIndicator.Inflation.comparison
#check GroupIndicator.Cyclic.kappa
#check GroupIndicator.Cyclic.cocycle
#check GroupIndicator.Cyclic.normalized
#check GroupIndicator.Cyclic.factor_kappa
#check GroupIndicator.Cyclic.order
#check GroupIndicator.Cyclic.order_rep
#check GroupIndicator.Cyclic.factor_period
#check GroupIndicator.Cyclic.root_pow
#check GroupIndicator.Cyclic.twist_cocycle
#check GroupIndicator.Cyclic.twist_factor
#check GroupIndicator.Cyclic.cyclic_inflation
#check GroupIndicator.Cyclic.printed_multiplier_failure
#check GroupIndicator.Cyclic.character_one
#check GroupIndicator.Cyclic.sum_ne_zero
#check GroupIndicator.Cyclic.printed_indicator_failure

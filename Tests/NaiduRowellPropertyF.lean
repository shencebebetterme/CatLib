/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:28:14 +08:00
-/
module

import CatLib.FusionCategory.Braid.Metaplectic
import CatLib.FusionCategory.Braid.NeutralCenter
import CatLib.FusionCategory.Braid.SmallDimension
import CatLib.FusionCategory.Braid.Two
import CatLib.Models.WZW.Metaplectic.Anyons
import CatLib.Models.WZW.Metaplectic.TypeBProperty
import CatLib.Models.WZW.Metaplectic.TypeDProperty
import CatLib.Models.TambaraYamagami.NeutralCenter
import CatLib.Models.TambaraYamagami.Center.PropertyF

/-! # Naidu and Rowell, A finiteness property for braided fusion categories -/

open CatLib

-- §2. Property F, transport and the group-theoretical criterion.
#print axioms ArtinBraid.PropertyF
#print axioms ArtinBraid.PropertyF.of_faithful
#print axioms IsGroupTheoreticalFusion.propertyF
#print axioms groupTheoretical_of_integral_nilpotent_braided
#print axioms groupTheoretical_of_adjoint_centralizer_le

-- §3. Theorems 3.3 and 3.5 from the indicated link entries.
#print axioms ClosedSimpleClasses.adjointSubcategory_le_of_half
#print axioms ClosedSimpleClasses.adjoint_le_of_half
#print axioms ClosedSimpleClasses.groupTheoretical_of_large_symmetric
#print axioms FusionCenter.PositiveRibbon.centralizes_of_link
#print axioms Metaplectic.symmetric_minor
#print axioms Metaplectic.groupTheoretical_of_minor
#print axioms Metaplectic.Table
#print axioms Metaplectic.Table.groupTheoretical
#print axioms Metaplectic.typeB
#print axioms Metaplectic.typeD

-- §4. Corollary 4.3 and Theorem 1.1(i), without self-duality.
#print axioms DegreeTwo.Small
#print axioms DegreeTwo.Small.integral
#print axioms DegreeTwo.intersection
#print axioms DegreeTwo.triple
#print axioms DegreeTwo.fixes_constituent
#print axioms DegreeTwo.nilpotent
#print axioms DegreeTwo.common_stabilizer
#print axioms DegreeTwo.centralizes_entry
#print axioms DegreeTwo.square_unit
#print axioms DegreeTwo.twist_one
#print axioms DegreeTwo.common_boson
#print axioms DegreeTwo.fixed_end
#print axioms DegreeTwo.pointed_target
#print axioms DegreeTwo.pointed_quotient
#print axioms DegreeTwo.Small.groupTheoretical
#print axioms DegreeTwo.weak_of_small_neutral
#print axioms DegreeTwo.propertyF

-- §4. Numerical obstructions and Theorem 1.1(ii).
#print axioms CommonDivisor.exists_neutral
#print axioms CommonDivisor.universal_card
#print axioms CommonDivisor.missing_degree
#print axioms CommonDivisor.fourth_power
#print axioms CommonDivisor.composite_square
#print axioms CommonDivisor.pointed_pq_cube
#print axioms CommonDivisor.small_nonpointed
#print axioms CommonDivisor.small_groupTheoretical
#print axioms CommonDivisor.modular_propertyF

-- §5. The neutral component of the center, Theorem 1.1(iv).
#print axioms FusionGrading.neutralRestriction_faithful
#print axioms FusionGrading.pointed_neutral
#print axioms FusionGrading.neutral_center_propertyF
#print axioms FusionGrading.tambara_yamagami

-- Orthogonal quantum models at level two and Theorem 3.3.
#print axioms WZW.Metaplectic.Hits.exact_row
#print axioms WZW.Metaplectic.chain_constant
#print axioms WZW.Metaplectic.Chain.dimension
#print axioms WZW.Metaplectic.Chain.row
#print axioms WZW.Metaplectic.Chain.powers
#print axioms WZW.Metaplectic.Chain.block_link
#print axioms WZW.Metaplectic.orthogonal
#print axioms WZW.Metaplectic.total_of_parity
#print axioms WZW.Metaplectic.Spectrum.parity
#print axioms WZW.Metaplectic.Spectrum.total
#print axioms WZW.Metaplectic.Spectrum.table
#print axioms WZW.TypeB.LevelTwo.chain
#print axioms WZW.TypeB.LevelTwo.gamma_dim
#print axioms WZW.TypeB.LevelTwo.self_entry
#print axioms WZW.TypeB.LevelTwo.cosine_block
#print axioms WZW.TypeB.LevelTwo.global_dim
#print axioms WZW.TypeB.LevelTwo.integral_iff
#print axioms WZW.TypeB.LevelTwo.table
#print axioms WZW.TypeB.LevelTwo.square
#print axioms WZW.TypeB.LevelTwo.propertyF

-- Theorem 3.5 and Theorem 1.1(iii) for even orthogonal degree.
#print axioms WZW.TypeD.LevelTwo.chain
#print axioms WZW.TypeD.LevelTwo.gamma_dim
#print axioms WZW.TypeD.LevelTwo.self_entry
#print axioms WZW.TypeD.LevelTwo.cosine_block
#print axioms WZW.TypeD.LevelTwo.right_phase
#print axioms WZW.TypeD.LevelTwo.spin_sign
#print axioms WZW.TypeD.LevelTwo.global_dim
#print axioms WZW.TypeD.LevelTwo.integral_iff
#print axioms WZW.TypeD.LevelTwo.table
#print axioms WZW.TypeD.LevelTwo.square
#print axioms WZW.TypeD.LevelTwo.propertyF

-- Proposition 5.3 and Remark 5.4.
#print axioms GaloisAlgebra.simple_lift
#print axioms GaloisAlgebra.rank_lower
#print axioms Deequivariantization.groupTheoretical_of_pointed_modules
#print axioms FusionGrading.groupTheoretical_neutral
#print axioms TwistedGradedVec.coboundary_of_fixed
#print axioms TwistedGradedVec.pointed_center_of_fixed
#print axioms TambaraYamagami.parityGrading
#print axioms TambaraYamagami.parity_degree
#print axioms TambaraYamagami.parity_faithful
#print axioms TambaraYamagami.evenLabels
#print axioms TambaraYamagami.evenRep
#print axioms TambaraYamagami.group_tensor
#print axioms TambaraYamagami.even_center_pointed
#print axioms TambaraYamagami.neutral_groupTheoretical
#print axioms TambaraYamagami.neutral_propertyF

-- Proposition 5.6 for the full center.
#print axioms Metaplectic.symmetric_family
#print axioms TambaraYamagami.Lagrangian.card
#print axioms TambaraYamagami.EvenData.centralizes
#print axioms TambaraYamagami.Double.symmetric_rows
#print axioms TambaraYamagami.Double.selected_mass
#print axioms TambaraYamagami.Double.integral
#print axioms TambaraYamagami.Double.lagrangian_propertyF
#print axioms TambaraYamagami.center_propertyF

-- All orthogonal ranks, including irrational spin dimensions.
#print axioms WZW.Metaplectic.odd_labels
#print axioms WZW.Metaplectic.odd_propertyF
#print axioms ArtinBraid.PropertyF.finite_multiplicities
#print axioms ArtinBraid.PropertyF.nonuniversal

example {n : ℕ} (hn : 1 ≤ n)
    (X S : WZW.W (WZW.Metaplectic.oddType hn) (WZW.Metaplectic.oddLevel n)) (m : ℕ) :
    (Set.range (Frobenius.braidMultiplicityAction ℂ X S m)).Finite :=
  ArtinBraid.PropertyF.finite_multiplicities ℂ (WZW.Metaplectic.odd_propertyF hn) X S m

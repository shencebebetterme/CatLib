/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:28:13 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Metaplectic
public import CatLib.FusionCategory.Braid.NeutralCenter
public import CatLib.FusionCategory.Braid.SmallDimension
public import CatLib.FusionCategory.Braid.Two
public import CatLib.Models.WZW.Metaplectic.TypeBProperty
public import CatLib.Models.WZW.Metaplectic.TypeDProperty
public import CatLib.Models.TambaraYamagami.NeutralCenter
public import CatLib.Models.TambaraYamagami.Center.PropertyF

/-! # Naidu and Rowell, A finiteness property for braided fusion categories -/

open CatLib

-- §2. Property F, transport and the group-theoretical criterion.
#check ArtinBraid.PropertyF
#check ArtinBraid.PropertyF.of_faithful
#check IsGroupTheoreticalFusion.propertyF
#check groupTheoretical_of_integral_nilpotent_braided
#check groupTheoretical_of_adjoint_centralizer_le

-- §3. Theorems 3.3 and 3.5 from the indicated link entries.
#check ClosedSimpleClasses.adjointSubcategory_le_of_half
#check ClosedSimpleClasses.adjoint_le_of_half
#check ClosedSimpleClasses.groupTheoretical_of_large_symmetric
#check FusionCenter.PositiveRibbon.centralizes_of_link
#check Metaplectic.symmetric_minor
#check Metaplectic.groupTheoretical_of_minor
#check Metaplectic.Table
#check Metaplectic.Table.groupTheoretical
#check Metaplectic.typeB
#check Metaplectic.typeD

-- §4. Corollary 4.3 and Theorem 1.1(i), without self-duality.
#check DegreeTwo.Small
#check DegreeTwo.Small.integral
#check DegreeTwo.intersection
#check DegreeTwo.triple
#check DegreeTwo.fixes_constituent
#check DegreeTwo.nilpotent
#check DegreeTwo.common_stabilizer
#check DegreeTwo.centralizes_entry
#check DegreeTwo.square_unit
#check DegreeTwo.twist_one
#check DegreeTwo.common_boson
#check DegreeTwo.fixed_end
#check DegreeTwo.pointed_target
#check DegreeTwo.pointed_quotient
#check DegreeTwo.propertyF

-- §4. Numerical obstructions and Theorem 1.1(ii).
#check CommonDivisor.exists_neutral
#check CommonDivisor.universal_card
#check CommonDivisor.missing_degree
#check CommonDivisor.fourth_power
#check CommonDivisor.composite_square
#check CommonDivisor.pointed_pq_cube
#check CommonDivisor.small_nonpointed
#check CommonDivisor.small_groupTheoretical
#check CommonDivisor.modular_propertyF

-- §5. The neutral component of the center, Theorem 1.1(iv).
#check FusionGrading.neutralRestriction_faithful
#check FusionGrading.pointed_neutral
#check FusionGrading.neutral_center_propertyF
#check FusionGrading.tambara_yamagami

-- Orthogonal quantum models at level two and Theorem 3.3.
#check WZW.Metaplectic.Hits.exact_row
#check WZW.Metaplectic.chain_constant
#check WZW.Metaplectic.Chain.dimension
#check WZW.Metaplectic.Chain.row
#check WZW.Metaplectic.Chain.powers
#check WZW.Metaplectic.Chain.block_link
#check WZW.Metaplectic.orthogonal
#check WZW.Metaplectic.total_of_parity
#check WZW.Metaplectic.Spectrum.parity
#check WZW.Metaplectic.Spectrum.total
#check WZW.Metaplectic.Spectrum.table
#check WZW.TypeB.LevelTwo.chain
#check WZW.TypeB.LevelTwo.gamma_dim
#check WZW.TypeB.LevelTwo.self_entry
#check WZW.TypeB.LevelTwo.cosine_block
#check WZW.TypeB.LevelTwo.global_dim
#check WZW.TypeB.LevelTwo.integral_iff
#check WZW.TypeB.LevelTwo.table
#check WZW.TypeB.LevelTwo.square
#check WZW.TypeB.LevelTwo.propertyF

-- Theorem 3.5 and Theorem 1.1(iii) for even orthogonal degree.
#check WZW.TypeD.LevelTwo.chain
#check WZW.TypeD.LevelTwo.gamma_dim
#check WZW.TypeD.LevelTwo.self_entry
#check WZW.TypeD.LevelTwo.cosine_block
#check WZW.TypeD.LevelTwo.right_phase
#check WZW.TypeD.LevelTwo.spin_sign
#check WZW.TypeD.LevelTwo.global_dim
#check WZW.TypeD.LevelTwo.integral_iff
#check WZW.TypeD.LevelTwo.table
#check WZW.TypeD.LevelTwo.square
#check WZW.TypeD.LevelTwo.propertyF

-- Proposition 5.3 and Remark 5.4.
#check GaloisAlgebra.simple_lift
#check GaloisAlgebra.rank_lower
#check Deequivariantization.groupTheoretical_of_pointed_modules
#check FusionGrading.groupTheoretical_neutral
#check TwistedGradedVec.coboundary_of_fixed
#check TwistedGradedVec.pointed_center_of_fixed
#check TambaraYamagami.parityGrading
#check TambaraYamagami.parity_degree
#check TambaraYamagami.parity_faithful
#check TambaraYamagami.evenLabels
#check TambaraYamagami.evenRep
#check TambaraYamagami.group_tensor
#check TambaraYamagami.even_center_pointed
#check TambaraYamagami.neutral_groupTheoretical
#check TambaraYamagami.neutral_propertyF

-- Proposition 5.6 for the full center.
#check Metaplectic.symmetric_family
#check TambaraYamagami.Lagrangian.card
#check TambaraYamagami.EvenData.centralizes
#check TambaraYamagami.Double.symmetric_rows
#check TambaraYamagami.Double.selected_mass
#check TambaraYamagami.Double.integral
#check TambaraYamagami.Double.lagrangian_propertyF
#check TambaraYamagami.center_propertyF

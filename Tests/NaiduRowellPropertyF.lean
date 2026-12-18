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

/-! # Naidu and Rowell, A finiteness property for braided fusion categories -/

open CatLib

-- §2. Property F, transport and the group-theoretical criterion.
#print axioms ArtinBraid.PropertyF
#print axioms ArtinBraid.PropertyF.of_faithful
#print axioms IsGroupTheoreticalFusion.propertyF
#print axioms groupTheoretical_of_integral_nilpotent_braided
#print axioms groupTheoretical_of_adjoint_centralizer_le

-- §3. Theorems 3.3 and 3.5 from the indicated link entries.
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

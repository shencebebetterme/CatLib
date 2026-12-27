/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:50:55 +08:00
-/
module

import CatLib.FusionCategory.Braid.WeaklyGroupTheoretical

/-! # Green and Nikshych, On the braid group representations coming from weakly group-theoretical fusion categories -/

open CatLib

-- §2. Weak integrality and passage to the integral part of a square.
#print axioms IsWeaklyGroupTheoreticalFusion.weaklyIntegral
#print axioms IsWeaklyGroupTheoreticalFusion.deligne
#print axioms IsWeaklyGroupTheoreticalFusion.subcategory
#print axioms IsWeaklyGroupTheoreticalFusion.center
#print axioms DiagonalBraid.integral_part
#print axioms DiagonalBraid.integral_descent
#print axioms DiagonalBraid.weak_reduction

-- §3. The integral core argument used in the reduction of Proposition 3.10.
#print axioms ClosedSimpleClasses.disjoint_adjoint
#print axioms LocalModules.disjoint_free
#print axioms FusionGrading.perfect_descent
#print axioms FusionGrading.perfect_step
#print axioms PerfectFusion.tannakian
#print axioms ClosedSimpleClasses.four_le_adjoint
#print axioms ClosedSimpleClasses.largest_even
#print axioms ClosedSimpleClasses.Tannakian.sup
#print axioms ClosedSimpleClasses.Characteristic.socle
#print axioms ClosedSimpleClasses.characteristic_tannakian
#print axioms ClosedSimpleClasses.exists_maximal_representation
#print axioms Deequivariantization.exists_crossed_recovery
#print axioms CrossedBraiding.neutralAction
#print axioms CrossedBraiding.larger_tannakian
#print axioms CrossedBraiding.gauging_nondegenerate_iff

-- §§4–6. Braid images and a group-theoretical diagonal construction.
#print axioms ArtinBraid.rep
#print axioms ArtinBraid.PropertyF
#print axioms ArtinBraid.PropertyF.reverse
#print axioms IsGroupTheoreticalFusion.center_propertyF
#print axioms FourSquaresPairing.quaternion_norm
#print axioms FourSquaresPairing.natural_graph
#print axioms FusionGrading.groupTheoretical_of_neutral
#print axioms DiagonalBraid.Blocks
#print axioms DiagonalBraid.Blocks.groupTheoretical
#print axioms DiagonalBraid.square_neutral_dim
#print axioms DiagonalBraid.Blocks.square
#print axioms DiagonalBraid.Blocks.tensor
#print axioms DiagonalBraid.Blocks.center_propertyF
#print axioms DiagonalBraid.pointedLabels
#print axioms CrossedBraiding.crossed_blocks
#print axioms CrossedBraiding.center_propertyF

-- §7. Diagonal descent and the main theorem.
#print axioms DiagonalBraid.tensor_square_eq
#print axioms DiagonalBraid.finite_of_tensor_square
#print axioms DiagonalBraid.finite_of_diagonal
#print axioms DiagonalBraid.center_descent
#print axioms DiagonalBraid.fiber_descent
#print axioms CrossedBraiding.gauging_propertyF
#print axioms CrossedBraiding.pointed_gauging
#print axioms CrossedBraiding.maximal_gauging
#print axioms Deequivariantization.propertyF
#print axioms IsWeaklyGroupTheoreticalFusion.integral_nondegenerate
#print axioms IsWeaklyGroupTheoreticalFusion.center_propertyF
#print axioms IsWeaklyGroupTheoreticalFusion.propertyF

-- Neither the Hom universe nor the object universe is tied to that of k.
example {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CategoryTheory.Category C]
    [FusionCategory k C] [CategoryTheory.BraidedCategory C] (h : IsWeaklyGroupTheoreticalFusion k C) :
    ArtinBraid.PropertyF C := h.propertyF

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:50:54 +08:00
-/
module

public import CatLib.FusionCategory.Braid.WeaklyGroupTheoretical

/-! # Green and Nikshych, On the braid group representations coming from weakly group-theoretical fusion categories -/

open CatLib

-- §2. Weak integrality and passage to the integral part of a square.
#check IsWeaklyGroupTheoreticalFusion.weaklyIntegral
#check IsWeaklyGroupTheoreticalFusion.deligne
#check IsWeaklyGroupTheoreticalFusion.subcategory
#check IsWeaklyGroupTheoreticalFusion.center
#check DiagonalBraid.integral_part
#check DiagonalBraid.integral_descent
#check DiagonalBraid.weak_reduction

-- §3. The integral core argument used in the reduction of Proposition 3.10.
#check ClosedSimpleClasses.disjoint_adjoint
#check LocalModules.disjoint_free
#check FusionGrading.perfect_descent
#check FusionGrading.perfect_step
#check PerfectFusion.tannakian
#check ClosedSimpleClasses.four_le_adjoint
#check ClosedSimpleClasses.largest_even
#check ClosedSimpleClasses.Tannakian.sup
#check ClosedSimpleClasses.Characteristic.socle
#check ClosedSimpleClasses.characteristic_tannakian
#check ClosedSimpleClasses.exists_maximal_representation
#check Deequivariantization.exists_crossed_recovery
#check CrossedBraiding.neutralAction
#check CrossedBraiding.larger_tannakian
#check CrossedBraiding.gauging_nondegenerate_iff

-- §§4–6. Braid images and a group-theoretical diagonal construction.
#check ArtinBraid.rep
#check ArtinBraid.PropertyF
#check ArtinBraid.PropertyF.reverse
#check IsGroupTheoreticalFusion.center_propertyF
#check FourSquaresPairing.quaternion_norm
#check FourSquaresPairing.natural_graph
#check FusionGrading.groupTheoretical_of_neutral
#check DiagonalBraid.Blocks
#check DiagonalBraid.Blocks.groupTheoretical
#check DiagonalBraid.square_neutral_dim
#check DiagonalBraid.Blocks.square
#check DiagonalBraid.Blocks.tensor
#check DiagonalBraid.Blocks.center_propertyF
#check DiagonalBraid.pointedLabels
#check CrossedBraiding.crossed_blocks
#check CrossedBraiding.center_propertyF

-- §7. Diagonal descent and the main theorem.
#check DiagonalBraid.tensor_square_eq
#check DiagonalBraid.finite_of_tensor_square
#check DiagonalBraid.finite_of_diagonal
#check DiagonalBraid.center_descent
#check DiagonalBraid.fiber_descent
#check CrossedBraiding.gauging_propertyF
#check CrossedBraiding.pointed_gauging
#check CrossedBraiding.maximal_gauging
#check Deequivariantization.propertyF
#check IsWeaklyGroupTheoreticalFusion.integral_nondegenerate
#check IsWeaklyGroupTheoreticalFusion.center_propertyF
#check IsWeaklyGroupTheoreticalFusion.propertyF

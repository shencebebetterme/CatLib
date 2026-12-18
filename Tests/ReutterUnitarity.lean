/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:04:39 +08:00
-/
module

import CatLib.FusionCategory.Unitarity.Equivalences
import CatLib.FusionCategory.Unitarity.ModuleEquivalences

/-! # Uniqueness of unitary structure for unitarizable fusion categories

David Reutter, arXiv:1906.09710v2. The finite proofs use powers of
positive squares and finiteness of isomorphism classes.
-/

open CatLib CatLib.Unitary

-- Section 1. Dagger categories and positive operators.
#print axioms CStarCategory
#print axioms UnitaryFusionCategory
#print axioms IsUnitaryIso
#print axioms CStarCategory.torsion
#print axioms CStarCategory.unitary_of_pow
#print axioms CStarCategory.add_square
#print axioms CStarCategory.simple_resolution
#print axioms PreservesDagger
#print axioms Unitary.IsUnitary

-- Section 2.1. Proposition 2.3 and Theorem 1.
#print axioms metric
#print axioms dagger_model
#print axioms map_unitary
#print axioms step
#print axioms stitch
#print axioms advance
#print axioms natural_root
#print axioms boundary
#print axioms DavydovYetter.finite_tensorator_classes
#print axioms defect
#print axioms defect_power
#print axioms boundary_normal
#print axioms boundary_commute
#print axioms power_cancel
#print axioms coisometry_of_root
#print axioms Unitary.normalize
#print axioms of_tensor
#print axioms unitary_model
#print axioms Unitary.equivalence

-- Section 2.3. Theorem 2.
#print axioms finite_monoidalTransformations
#print axioms Unitary.adjoint
#print axioms adjoint_monoidal
#print axioms finite_order
#print axioms unitary_comparison

-- Section 2.4. Theorem 5.
#print axioms braided_equivalence

-- Module categories. Theorem 8.
#print axioms Modules.DaggerAction
#print axioms RightExactModuleFunctor.semisimple_of_multifusion
#print axioms Modules.repetition
#print axioms Modules.advance
#print axioms Modules.boundary
#print axioms Modules.defect
#print axioms Modules.defect_power
#print axioms Modules.boundary_normal
#print axioms Modules.boundary_commute
#print axioms Modules.normalize
#print axioms Modules.equivalence

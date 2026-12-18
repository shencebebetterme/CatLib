/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:04:38 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivalences
public import CatLib.FusionCategory.Unitarity.ModuleEquivalences

/-! # Uniqueness of unitary structure for unitarizable fusion categories

David Reutter, arXiv:1906.09710v2. The finite proofs use powers of
positive squares and finiteness of isomorphism classes.
-/

open CatLib CatLib.Unitary

-- Section 1. Dagger categories and positive operators.
#check CStarCategory
#check UnitaryFusionCategory
#check IsUnitaryIso
#check CStarCategory.torsion
#check CStarCategory.unitary_of_pow
#check CStarCategory.add_square
#check CStarCategory.simple_resolution
#check PreservesDagger
#check Unitary.IsUnitary

-- Section 2.1. Proposition 2.3 and Theorem 1.
#check metric
#check dagger_model
#check map_unitary
#check step
#check stitch
#check advance
#check natural_root
#check boundary
#check DavydovYetter.finite_tensorator_classes
#check defect
#check defect_power
#check boundary_normal
#check boundary_commute
#check power_cancel
#check coisometry_of_root
#check Unitary.normalize
#check of_tensor
#check unitary_model
#check Unitary.equivalence

-- Section 2.3. Theorem 2.
#check finite_monoidalTransformations
#check Unitary.adjoint
#check adjoint_monoidal
#check finite_order
#check unitary_comparison

-- Section 2.4. Theorem 5.
#check braided_equivalence

-- Module categories. Theorem 8.
#check Modules.DaggerAction
#check RightExactModuleFunctor.semisimple_of_multifusion
#check Modules.repetition
#check Modules.advance
#check Modules.boundary
#check Modules.defect
#check Modules.defect_power
#check Modules.boundary_normal
#check Modules.boundary_commute
#check Modules.normalize
#check Modules.equivalence

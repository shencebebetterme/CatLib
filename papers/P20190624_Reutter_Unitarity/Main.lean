/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:04:38 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Lifting.LatticeExample
public import CatLib.FusionCategory.Unitarity.Equivalences
public import CatLib.FusionCategory.Unitarity.ModuleEquivalences
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Diagrams
public import CatLib.FusionCategory.Unitarity.PositiveNormalization

/-! # Uniqueness of unitary structure for unitarizable fusion categories

David Reutter, arXiv:1906.09710v2. The paper's equivalences and the
extension to arbitrary tensor functors share the bimodule construction.
The finite tensorator argument and the module averaging proof are also checked.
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
#check replace_tensor
#check replace_braided_tensor
#check isUnitarizable_iff_conjugate
#check isUnitarizable_iff_positive
#check unitary_comparison_transport
#check unique_positive_conjugation
#check unique_positive_normalization
#check Unitary.equivalence
#check Unitary.replace_equivalence
#check Unitary.unique_over

-- Section 2.3. Theorem 2.
#check finite_monoidalTransformations
#check Unitary.adjoint
#check adjoint_monoidal
#check finite_order
#check unitary_comparison

-- Section 2.4. Theorem 5.
#check braided_equivalence
#check replace_braided_equivalence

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
#check TensorCategory.actionMetric_covariant
#check TensorCategory.actionMetric_isIso
#check TensorCategory.unitary_lineators_of_dagger
#check TensorCategory.exists_iso_unitary_leftLinear
#check Modules.normalize
#check IsModuleNatTrans.iff_oplax
#check Modules.replace_equivalence
#check Modules.equivalence

-- Sections 1.4–2.1. Polar decomposition and the arbitrary semisimple case.
#check CStarCategory.Positive
#check CStarCategory.Positive.has_root
#check CStarCategory.Positive.intertwine
#check CStarCategory.root_natural
#check CStarCategory.modulus_positive
#check CStarCategory.phase_unitary
#check CStarCategory.polar
#check CStarCategory.root_square_natural
#check CStarCategory.positive_iff
#check CStarCategory.positive_root
#check CStarCategory.natural_polar
#check CStarCategory.dagger_equivalence
#check CStarCategory.Resolution.orthogonal
#check CStarCategory.Resolution.orthogonal_proj
#check CStarCategory.SemisimpleDagger.model
#check structure_quotient
#check phase_left
#check phase_right
#check unitaryPart
#check unitaryPart_unitary
#check PositiveStructure
#check positive_extend
#check polar_structures
#check HasPolarFactorization
#check categorified_polar
#check semisimple_of_sums
#check dagger_model_unique
#check semisimple_polar
#check semisimple_equivalence
#check positiveRepresentative_iff
#check polar_representatives

-- Remark 2.5. The lattice twist and the obstruction for abelian gradings.
#check CatLib.TensorCategory.VecG.infinite_simpleClass
#check CatLib.TensorCategory.VecG.unitarizable_iff
#check CatLib.TensorCategory.VecG.lattice_obstruction

-- Automatic unitarity for Corollary 6. Galindo, Theorem 3.2.
#check order_bound
#check Crossing.maximum
#check Crossing.tensor_bend
#check Crossing.contraction
#check Crossing.simple_unitary
#check automatic_braiding

-- Corollaries 3, 6 and 7.
#check EquivalenceGroupoid.Obj.unitary_braid
#check EquivalenceGroupoid.Obj.surjective
#check EquivalenceGroupoid.Cell.unitary
#check EquivalenceGroupoid.bicategory
#check EquivalenceGroupoid.forget
#check EquivalenceGroupoid.replace
#check EquivalenceGroupoid.local_equivalence
#check EquivalenceGroupoid.biequivalence
#check EquivalenceGroupoid.quasiInverse
#check EquivalenceGroupoid.all_equivalences
#check EquivalenceGroupoid.exists_equivalence_iff
#check EquivalenceGroupoid.diagram_biequivalence
#check EquivalenceGroupoid.unitaryDiagram
#check EquivalenceGroupoid.simultaneous_comparison

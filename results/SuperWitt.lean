/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:56:55 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Stabilization
public import CatLib.FusionCategory.SuperWitt.Simple.CompleteFactors
public import CatLib.FusionCategory.SuperWitt.Simple.UnitaryFactors
public import CatLib.FusionCategory.Fermionic.FieldKernel
public import CatLib.FusionCategory.SuperWitt.DeligneSuperization

public import CatLib.FusionCategory.SuperWitt.LiftTransport

public import CatLib.FusionCategory.Fermionic.IsingGenerator
public import CatLib.FusionCategory.ModularExtension.Sixteen.KitaevIndices

public import CatLib.FusionCategory.ModularExtension.Minimal.AdditiveInvariant
public import CatLib.FusionCategory.ModularExtension.Sixteen.Charge
public import CatLib.Witt
public import CatLib.FusionCategory.Fermionic.Torsor
public import CatLib.FusionCategory.Fermionic.WeakGeneration

/-! # Slightly degenerate categories and the super-Witt group -/

-- Over a symmetric base the relative product gives a finite abelian group.
-- A marking of the Müger center specifies its action on extensions.
#check CatLib.TensorCategory.finite_minimalMext
#check CatLib.TensorCategory.isMinimalExtension_ofBraided
#check CatLib.TensorCategory.MinimalExtension.exists_product
#check CatLib.TensorCategory.MinimalExtension.mul_eq_of_isRelativeProduct
#check CatLib.FusionCategory.IsRelativeProduct.isMinimalExtension
#check CatLib.TensorCategory.MinimalExtension.relativeAction
#check CatLib.TensorCategory.MinimalExtension.smul_eq_of_isRelativeProduct
#check CatLib.TensorCategory.MinimalExtension.existsUnique_smul_eq
#check CatLib.TensorCategory.MinimalExtension.relativeTorsor

-- On super vector spaces minimality is equivalent to dimension four.
#check CatLib.TensorCategory.isMinimalExtension_sVec_iff_globalDim_eq_four
#check CatLib.TensorCategory.exists_isCondensable_and_nonempty_mon_iso_diagonal
#check CatLib.TensorCategory.isRelativeProductOverSVec_iff_exists_isRelativeProduct
#check CatLib.TensorCategory.MinimalExtension.exists_isGluingAlgebra
#check CatLib.TensorCategory.Mext.equivMinimalSVec
#check CatLib.TensorCategory.Mext.cyclicEquiv
#check CatLib.TensorCategory.Mext.charge
#check CatLib.TensorCategory.Mext.exp_charge
#check CatLib.TensorCategory.HalfCharges.rootEquiv
#check CatLib.TensorCategory.MinimalExtension.additiveInvariantEquiv_forget
#check CatLib.TensorCategory.MinimalExtension.additiveInvariant_of_product
#check CatLib.TensorCategory.MinimalExtension.additiveInvariant_eq
#check CatLib.TensorCategory.MinimalExtension.type_of_half_index
#check CatLib.TensorCategory.Sixteen.odd_trace
#check CatLib.TensorCategory.IsMinimalExtension.ising_of_odd
#check CatLib.TensorCategory.IsMinimalExtension.pointed_of_even
#check CatLib.TensorCategory.IsMinimalExtension.toricCode
#check CatLib.TensorCategory.IsMinimalExtension.threeFermion
#check CatLib.Fermionic.Extension.not_equivalent_of_cls_ne
#check CatLib.TensorCategory.MinimalExtension.invariantRootEquiv
#check CatLib.TensorCategory.MinimalExtension.cls_eq_one_iff
#check CatLib.TensorCategory.MinimalExtension.cyclicEquiv

-- The two families and the count for a unitary slightly degenerate base.
#check CatLib.TensorCategory.MinimalExtension.kindEquiv
#check CatLib.TensorCategory.MinimalExtension.mk_eq_kindEquiv_inl_iff
#check CatLib.TensorCategory.MinimalExtension.mk_eq_kindEquiv_inr_iff
#check CatLib.TensorCategory.MinimalExtension.card_kinds
#check CatLib.TensorCategory.Mext.equivMinimal
#check CatLib.TensorCategory.card_mext_eq_sixteen_of_isSlightlyDegenerate
#check CatLib.TensorCategory.card_mext_eq_sixteen

-- The transparent subcategory is braided equivalent to `sVec`.
-- The crossing on the square of the odd line is `-𝟙`.
#check CatLib.SVec.oddLine_crossing
#check CatLib.IsSlightlyDegenerate
#check CatLib.SuperWitt.Model
#check CatLib.SuperWitt.Over.center

-- Complementary embeddings realize the relative Deligne product over their
-- common center. Its dimension is `FPdim(C) * FPdim(D) / 2`.
#check CatLib.SuperWitt.Product
#check CatLib.SuperWitt.Product.intersection_eq_center
#check CatLib.SuperWitt.Product.baseEquivalence
#check CatLib.SuperWitt.Product.relativeProduct
#check CatLib.SuperWitt.Product.relativeProductBraided
#check CatLib.SuperWitt.Product.fpDim

-- The group presentation uses braided equivalences, products over `sVec`
-- and relative centers. Reversing the braiding gives the inverse.
#check CatLib.SuperWittGroup
#check CatLib.SuperWitt.classOf
#check CatLib.SuperWitt.Product.add
#check CatLib.SuperWitt.Model.centerProduct
#check CatLib.SuperWitt.sVec_zero
#check CatLib.SuperWitt.reverse_class
#check CatLib.SuperWitt.existsUnique_descend

-- Extension of scalars sends `[C]` to `[C ⊠ sVec]`. A minimal modular
-- extension of `B` maps to `[B]`.
#check CatLib.Witt.Model.tensorSVec
#check CatLib.SuperWitt.baseChange
#check CatLib.SuperWitt.baseChange_classOf
#check CatLib.SuperWitt.isMinimalExtension_iff
#check CatLib.SuperWitt.baseChange_of_minimalExtension
#check CatLib.SuperWitt.baseChange_eq_zero_of_fpDim_four

-- Over the complex numbers every generator has a minimal extension.
#check CatLib.SuperCenter.exists_minimalExtension
#check CatLib.SuperWitt.Model.exists_minimalExtension
#check CatLib.SuperWitt.baseChange_surjective
#check CatLib.SuperWitt.exists_split_representative
#check CatLib.SuperWitt.classOf_surjective

-- Witt classes of extensions, without a chosen initial extension.
#check CatLib.Fermionic.exists_extension
#check CatLib.Fermionic.sixteen
#check CatLib.Fermionic.realizedEquiv
#check CatLib.Fermionic.card_realized

-- The kernel and the actual fibers, for an arbitrary complex base.
#check CatLib.Fermionic.Extends.cancel_left
#check CatLib.SuperWitt.factors_iff
#check CatLib.SuperWitt.baseChange_ker
#check CatLib.Fermionic.kernel_eq_isingSubgroup
#check CatLib.SuperWitt.quotientEquiv
#check CatLib.SuperWitt.isingEquiv
#check CatLib.SuperWitt.card_fiber
#check CatLib.SuperWitt.baseChange_eq_classOf_iff

-- Extensions marked by the base embedding.
#check CatLib.Fermionic.Extension.card
#check CatLib.Fermionic.Extension.over_iff
#check CatLib.Fermionic.Extension.over_iff_braided
#check CatLib.Fermionic.Extension.fiberEquiv
#check CatLib.Fermionic.Extension.witt_vadd
#check CatLib.Fermionic.Extension.witt_vsub
#check CatLib.Fermionic.Extension.enumerate

-- Unitary realizations of all lifts over a fixed unitary base.
#check CatLib.SuperCenter.exists_unitaryMinimalExtension
#check CatLib.Fermionic.exists_unitary_extension
#check CatLib.Fermionic.unitary_sixteen
#check CatLib.Fermionic.unitary_iff_baseChange
#check CatLib.Fermionic.card_unitary
#check CatLib.Fermionic.unitary_representative
#check CatLib.Fermionic.Extends.pseudoUnitary

-- Equivalences preserve the ribbon and the unitary comparison over the base.
#check CatLib.Fermionic.UnitaryClosure.equivalent_iff
#check CatLib.Fermionic.UnitaryClosure.equivalent_iff_witt
#check CatLib.Fermionic.UnitaryClosure.classesEquiv
#check CatLib.Fermionic.UnitaryClosure.card
#check CatLib.Fermionic.UnitaryClosure.markedEquiv
#check CatLib.Fermionic.UnitaryClosure.card_marked
#check CatLib.Fermionic.UnitaryClosure.card_zesting_orbits

-- Relative products realize addition over sVec and translation over the base.
#check CatLib.Fermionic.Extension.relativeProduct_iff
#check CatLib.Fermionic.Extension.isingIndex
#check CatLib.Fermionic.Extension.glue_eq_iff
#check CatLib.Fermionic.Extension.glue_eq_productEquiv
#check CatLib.Fermionic.Extension.add_eq_mul
#check CatLib.Fermionic.Extension.add_eq_iff
#check CatLib.Fermionic.Extension.glue_assoc
#check CatLib.Fermionic.Extension.glueEquiv
#check CatLib.Fermionic.Extension.glue_iff_difference
#check CatLib.Fermionic.Zest.Marked.relativeProduct_step
#check CatLib.Fermionic.UnitaryClosure.glueEquiv_eq_iff
#check CatLib.Fermionic.UnitaryClosure.exists_relativeProduct

-- Braiding parameters and the Ising subgroup
#check CatLib.TensorCategory.Sixteen.Kitaev.card_solutions
#check CatLib.TensorCategory.Sixteen.Kitaev.table
#check CatLib.TensorCategory.Sixteen.Kitaev.isStandard_of_charge
#check CatLib.Witt.Model.ising_generator
#check CatLib.Witt.card_isingSubgroup
#check CatLib.Witt.Model.order_of_ising
#check CatLib.Fermionic.kernel_generated_by_ising

-- Condensation, specialization and extension of scalars
#check CatLib.SuperWitt.exists_product
#check CatLib.SuperWitt.classOf_surjective_over
#check CatLib.SuperWitt.exists_anisotropic
#check CatLib.SuperWitt.Model.exists_minimalExtension_over
#check CatLib.SuperWitt.baseChange_surjective_over

-- The kernel and the fibers in characteristic zero
#check CatLib.SuperWitt.class_eq_iff_stablyEquivalent
#check CatLib.SuperWitt.class_eq_zero_iff_isRelativeCenter
#check CatLib.SuperWitt.baseChange_of_deligne
#check CatLib.SuperWitt.kernel_eq_isingSubgroup
#check CatLib.SuperWitt.kernel_generated_by_ising
#check CatLib.SuperWitt.cyclic_ker
#check CatLib.SuperWitt.card_fiber_over
#check CatLib.SuperWitt.baseChange_eq_classOf_iff_over
#check CatLib.SuperWitt.ChangeField.transport_baseChange

/-! ## Relative centers and reduction by a maximal connected étale algebra -/

#check CatLib.SuperWitt.class_eq_iff_commonRelativeCenter
#check CatLib.SuperWitt.class_eq_iff_braided
#check CatLib.SuperWitt.condense_anisotropic_iff
#check CatLib.SuperWitt.class_eq_iff_local
#check CatLib.SuperWitt.anisotropic_iff_minimal_dimension
#check CatLib.SuperWitt.isMax_iff_largest_dimension

/-! ## Subcategories and factors

Over ℂ assume the slightly degenerate category has no nontrivial
Tannakian subcategory. The full lattice also includes subcategories
that omit the transparent fermion.
-/

#check CatLib.ClosedSimpleClasses.intervalOrder_fpDim_div
#check CatLib.ClosedSimpleClasses.nonpointed_atom_le_sup_iff
#check CatLib.SuperWitt.Model.saturationEquivalence
#check CatLib.SuperWitt.SSimple
#check CatLib.SuperWitt.split
#check CatLib.SuperWitt.generates_iff
#check CatLib.SuperWitt.decomposition
#check CatLib.SuperWitt.decomposition_inside
#check CatLib.SuperWitt.factorOrder
#check CatLib.SuperWitt.meet_inherited
#check CatLib.SuperWitt.nondegenerate_iff_not_contains_center
#check CatLib.SuperWitt.restricted_factor_iff
#check CatLib.SuperWitt.factorInterval
#check CatLib.SuperWitt.fpDim_subcategory
#check CatLib.SuperWitt.decomposition_unique
#check CatLib.SuperWitt.ordinarySplit
#check CatLib.SuperWitt.ordinary_decomposition
#check CatLib.SuperWitt.ordinary_baseChange
#check CatLib.SuperWitt.SSimple.ordinaryComplement_iff
#check CatLib.SuperWitt.fullFactorOrder
#check CatLib.SuperWitt.fullFactorOrder_centralizer

/-! ## Unitarizability and pseudo-unitarity over ℂ -/

#check CatLib.SuperWitt.pseudoUnitarySubgroup
#check CatLib.SuperWitt.unitarizableSubgroup
#check CatLib.SuperWitt.baseChange_mem_pseudoUnitary_iff
#check CatLib.SuperWitt.baseChange_mem_unitarizable_iff
#check CatLib.SuperWitt.unitaryBaseChange_surjective
#check CatLib.SuperWitt.unitaryBaseChange_ker
#check CatLib.SuperWitt.unitaryQuotientEquiv
#check CatLib.SuperWitt.mem_pseudoUnitary_iff_local
#check CatLib.SuperWitt.mem_unitarizable_iff_local
#check CatLib.SuperWitt.mem_pseudoUnitary_iff_local_factors
#check CatLib.SuperWitt.mem_unitarizable_iff_local_factors
#check CatLib.SuperWitt.Product.pseudoUnitary_iff
#check CatLib.SuperWitt.Product.unitaryModel_iff
#check CatLib.SuperWitt.Over.unitaryModel_iff
#check CatLib.SuperWitt.isUnitaryRelativeCenter_iff
#check CatLib.SuperWitt.class_eq_iff_unitary_commonRelativeCenter
#check CatLib.SuperWitt.pseudoUnitary_subcategory_iff
#check CatLib.SuperWitt.unitaryModel_subcategory_iff

-- These equivalences isolate the remaining unitarity questions.
#check CatLib.Witt.unitaryModel_of_pseudoUnitary_iff_centers
#check CatLib.SuperWitt.unitaryModel_of_pseudoUnitary_iff_centers
#check CatLib.Witt.unitarizableSubgroup_eq_iff_ssimple
#check CatLib.SuperWitt.unitarizableSubgroup_eq_iff_ssimple

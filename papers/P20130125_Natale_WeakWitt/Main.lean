/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:12:23 +08:00
-/
module

public import CatLib.FusionCategory.Witt.WeakGeneration
public import CatLib.FusionCategory.PrimeDegrees.SmallDimensions
public import papers.P20130125_Natale_WeakWitt.MissingOrders
public import CatLib.FusionCategory.SuperWitt.WeakPointed
public import CatLib.FusionCategory.Witt.WeakCenter
public import CatLib.Models.WZW.WittGeneration.Natale
public import CatLib.Models.WZW.WittGeneration.Forms

/-! # Natale, On weakly group-theoretical non-degenerate braided fusion categories -/

open CatLib

-- §§3–4. Reduction by a Tannakian subcategory.
#check Deequivariantization.exists_crossed_recovery
#check Deequivariantization.exists_faithful_grading
#check PrimeDegrees.orbit_multiple
#check PrimeDegrees.simple_multiple
#check PrimeDegrees.Powers.descent
#check PrimeDegrees.lift_solvable
#check PrimeDegrees.reduction_order

-- §5. Theorem 5.3.
#check ClosedSimpleClasses.characteristic_tannakian
#check ClosedSimpleClasses.WeaklyAnisotropic.classification
#check Witt.tannakian_or_split

-- §6. Lemma 6.1 and Theorem 6.2.
#check Witt.Model.condense_weak
#check Witt.Model.condense_integral
#check Witt.Reduces.weak
#check Witt.Reduces.integral
#check Witt.trivial_tannakian
#check Witt.weaklyAnisotropic_of_anisotropic
#check Witt.nilpotent_of_anisotropic
#check Witt.weak_representative
#check Witt.integral_representative
#check Witt.pointedSubgroup
#check Witt.isingSubgroup
#check Witt.integral_mem_pointed
#check Witt.pointed_or_single_ising
#check Witt.weak_mem_pointed_ising

-- §7. Single-prime simple dimensions and a square-free cofactor.
#check PrimeDegrees.stabilizer_of_common
#check PrimeDegrees.Powers.transparent
#check PrimeDegrees.Powers.quotient
#check PrimeDegrees.solvable_of_adjoint
#check PrimeDegrees.Powers.solvable
#check PrimeDegrees.solvable
#check PrimeDegrees.square_dvd
#check PrimeDegrees.solvable_of_prime_squarefree
#check PrimeDegrees.small_symmetric
#check PrimeDegrees.no_odd_power
#check PrimeDegrees.no_common
#check PrimeDegrees.pointed_of_support
#check PrimeDegrees.solvable_of_square_bound
#check PrimeDegrees.solvable_of_two_prime_squarefree
#check PrimeDegrees.weak_of_two_prime_squarefree

-- §8. Corrected arithmetic split and both dimension bounds.
#check NataleWeakWitt.missed_even
#check NataleWeakWitt.missed_odd
#check PrimeDegrees.square_decomposition
#check PrimeDegrees.small_order_cases
#check PrimeDegrees.Exceptional.solvable
#check PrimeDegrees.Exceptional.no_sum
#check PrimeDegrees.exceptional_center
#check PrimeDegrees.pair_bound
#check PrimeDegrees.exceptional_pointed
#check PrimeDegrees.small_solvable
#check PrimeDegrees.below_1800
#check PrimeDegrees.weak_below_1800
#check PrimeDegrees.odd_below_33075

-- Remark 6.4. Scalar extension of a weakly group-theoretical class.
#check SuperWitt.pointed_lift
#check SuperWitt.pointed_complement
#check SuperWitt.weak_pointed

-- Corollary 6.5. Integral nilpotent presentations of the center.
#check Witt.IsCenter.integral_nilpotent
#check Witt.integral_nilpotent_center

-- Corollary 6.3. Generation by type A at levels one and two.
#check TorsionCongruence.one
#check TorsionCongruence.eighth
#check Signature.Pointed.Presents.eighth
#check Signature.Pointed.split_product
#check Witt.anisotropic_of_squarefree
#check Signature.Pointed.two_square
#check Signature.Pointed.primary_mem
#check Fermionic.ising_le
#check Fermionic.weak_pointed_ising
#check Fermionic.weak_mem
#check WZW.Generation.presents
#check WZW.Generation.crossing
#check WZW.Generation.embedding_test
#check WZW.Generation.difference
#check WZW.Generation.generate
#check WZW.Generation.gauss_one
#check WZW.Generation.global_one
#check WZW.Generation.quantum_two
#check WZW.Generation.typeA_le
#check WZW.Generation.ising
#check WZW.Generation.pointed_le
#check WZW.Generation.weak_typeA
#check WZW.Generation.weak_affine

-- Corollary 6.3. Algebraic descent and change of field for Witt groups.
#check ScalarExtension.Specializes.unique
#check ScalarExtension.Specializes.eventually
#check ScalarExtension.Specializes.tensor
#check ScalarExtension.iso_descent
#check ScalarExtension.etale_descent
#check Witt.ChangeField.common
#check Witt.ChangeField.dimension
#check Witt.ChangeField.lagrangian
#check Witt.ChangeField.zero
#check Witt.ChangeField.product
#check Witt.ChangeField.embedding
#check Witt.ChangeField.injective
#check Witt.ChangeField.algebraic
#check Witt.ChangeField.form
#check Witt.ChangeField.tower
#check Witt.ChangeField.trans
#check Witt.ChangeField.exists_form
#check Witt.ChangeField.surjective
#check Witt.ChangeField.equivalence
#check Witt.ChangeField.transport
#check Witt.ChangeField.properties
#check Witt.ChangeField.weak
#check WZW.Generation.form
#check WZW.Generation.Form.over
#check WZW.Generation.Form.class_eq
#check WZW.Generation.independent
#check WZW.Generation.weak_generated
#check WZW.Generation.weak_affine_over
#check WZW.Generation.weak_over

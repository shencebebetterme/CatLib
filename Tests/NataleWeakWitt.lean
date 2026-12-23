/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:12:23 +08:00
-/
module

import CatLib.FusionCategory.Witt.WeakGeneration
import CatLib.FusionCategory.PrimeDegrees.SmallDimensions
import papers.P20130125_Natale_WeakWitt.MissingOrders
import CatLib.FusionCategory.SuperWitt.WeakPointed
import CatLib.FusionCategory.Witt.WeakCenter
import CatLib.Models.WZW.WittGeneration.Natale
import CatLib.Models.WZW.WittGeneration.Forms

/-! # Natale, On weakly group-theoretical non-degenerate braided fusion categories -/

open CatLib

-- §§3–4. Reduction by a Tannakian subcategory.
#print axioms Deequivariantization.exists_crossed_recovery
#print axioms Deequivariantization.exists_faithful_grading
#print axioms PrimeDegrees.orbit_multiple
#print axioms PrimeDegrees.simple_multiple
#print axioms PrimeDegrees.Powers.descent
#print axioms PrimeDegrees.lift_solvable
#print axioms PrimeDegrees.reduction_order

-- §5. Theorem 5.3.
#print axioms ClosedSimpleClasses.characteristic_tannakian
#print axioms ClosedSimpleClasses.WeaklyAnisotropic.classification
#print axioms Witt.tannakian_or_split

-- §6. Lemma 6.1 and Theorem 6.2.
#print axioms Witt.Model.condense_weak
#print axioms Witt.Model.condense_integral
#print axioms Witt.Reduces.weak
#print axioms Witt.Reduces.integral
#print axioms Witt.trivial_tannakian
#print axioms Witt.weaklyAnisotropic_of_anisotropic
#print axioms Witt.nilpotent_of_anisotropic
#print axioms Witt.weak_representative
#print axioms Witt.integral_representative
#print axioms Witt.pointedSubgroup
#print axioms Witt.isingSubgroup
#print axioms Witt.integral_mem_pointed
#print axioms Witt.pointed_or_single_ising

open Witt in
example {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (Z : Model K)
    (w : IsWeaklyGroupTheoreticalFusion K Z.C) :
    (∃ B : Model K, IsPointedTensorCategory (C := B.C) ∧ classOf Z = classOf B) ∨
    (∃ B I : Model K, IsPointedTensorCategory (C := B.C) ∧
      fusionGlobalFPDim (C := I.C) K = 4 ∧ ¬ IsPointedTensorCategory (C := I.C) ∧
      classOf Z = classOf B + classOf I) :=
  pointed_or_single_ising w

#print axioms Witt.weak_mem_pointed_ising

-- §7. Single-prime simple dimensions and a square-free cofactor.
#print axioms PrimeDegrees.stabilizer_of_common
#print axioms PrimeDegrees.Powers.transparent
#print axioms PrimeDegrees.Powers.quotient
#print axioms PrimeDegrees.solvable_of_adjoint
#print axioms PrimeDegrees.Powers.solvable
#print axioms PrimeDegrees.solvable
#print axioms PrimeDegrees.square_dvd
#print axioms PrimeDegrees.solvable_of_prime_squarefree
#print axioms PrimeDegrees.small_symmetric
#print axioms PrimeDegrees.no_odd_power
#print axioms PrimeDegrees.no_common
#print axioms PrimeDegrees.pointed_of_support
#print axioms PrimeDegrees.solvable_of_square_bound
#print axioms PrimeDegrees.solvable_of_two_prime_squarefree
#print axioms PrimeDegrees.weak_of_two_prime_squarefree

-- §8. Corrected arithmetic split and both dimension bounds.
#print axioms NataleWeakWitt.missed_even
#print axioms NataleWeakWitt.missed_odd
#print axioms PrimeDegrees.square_decomposition
#print axioms PrimeDegrees.small_order_cases
#print axioms PrimeDegrees.Exceptional.solvable
#print axioms PrimeDegrees.Exceptional.no_sum
#print axioms PrimeDegrees.exceptional_center
#print axioms PrimeDegrees.pair_bound
#print axioms PrimeDegrees.exceptional_pointed
#print axioms PrimeDegrees.small_solvable
#print axioms PrimeDegrees.below_1800
#print axioms PrimeDegrees.weak_below_1800
#print axioms PrimeDegrees.odd_below_33075

-- Remark 6.4. Scalar extension of a weakly group-theoretical class.
#print axioms SuperWitt.pointed_lift
#print axioms SuperWitt.pointed_complement
#print axioms SuperWitt.weak_pointed

-- Corollary 6.5. Integral nilpotent presentations of the center.
#print axioms Witt.IsCenter.integral_nilpotent
#print axioms Witt.integral_nilpotent_center

-- Corollary 6.3. Generation by type A at levels one and two.
#print axioms TorsionCongruence.one
#print axioms TorsionCongruence.eighth
#print axioms Signature.Pointed.Presents.eighth
#print axioms Signature.Pointed.split_product
#print axioms Witt.anisotropic_of_squarefree
#print axioms Signature.Pointed.two_square
#print axioms Signature.Pointed.primary_mem
#print axioms Fermionic.ising_le
#print axioms Fermionic.weak_mem
#print axioms WZW.Generation.presents
#print axioms WZW.Generation.crossing
#print axioms WZW.Generation.embedding_test
#print axioms WZW.Generation.difference
#print axioms WZW.Generation.generate
#print axioms WZW.Generation.gauss_one
#print axioms WZW.Generation.global_one
#print axioms WZW.Generation.quantum_two
#print axioms WZW.Generation.typeA_le
#print axioms WZW.Generation.ising
#print axioms WZW.Generation.pointed_le
#print axioms WZW.Generation.weak_typeA
#print axioms WZW.Generation.weak_affine

-- Corollary 6.3. Algebraic descent and change of field for Witt groups.
#print axioms ScalarExtension.Specializes.unique
#print axioms ScalarExtension.Specializes.eventually
#print axioms ScalarExtension.Specializes.tensor
#print axioms ScalarExtension.iso_descent
#print axioms ScalarExtension.etale_descent
#print axioms Witt.ChangeField.common
#print axioms Witt.ChangeField.dimension
#print axioms Witt.ChangeField.lagrangian
#print axioms Witt.ChangeField.zero
#print axioms Witt.ChangeField.product
#print axioms Witt.ChangeField.embedding
#print axioms Witt.ChangeField.injective
#print axioms Witt.ChangeField.algebraic
#print axioms Witt.ChangeField.form
#print axioms Witt.ChangeField.tower
#print axioms Witt.ChangeField.trans
#print axioms Witt.ChangeField.exists_form
#print axioms Witt.ChangeField.surjective
#print axioms Witt.ChangeField.equivalence
#print axioms Witt.ChangeField.transport
#print axioms Witt.ChangeField.properties
#print axioms Witt.ChangeField.weak
#print axioms WZW.Generation.form
#print axioms WZW.Generation.Form.over
#print axioms WZW.Generation.Form.class_eq
#print axioms WZW.Generation.independent
#print axioms WZW.Generation.weak_generated
#print axioms WZW.Generation.weak_affine_over
#print axioms WZW.Generation.weak_over

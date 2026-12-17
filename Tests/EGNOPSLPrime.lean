/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:43:43 +08:00
-/
import CatLib.RepresentationTheory.Projective.PSLPrime

open CatLib
open scoped MatrixGroups

universe w

example {S : Type*} [Group S] {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 4 ≤ n) (e : S ≃* PSL(n,F)) : HasHowlettIsaacsPrime.{w} S :=
  .of_mulEquiv e (.psl_of_four_le F hn)

#check HasHowlettIsaacsPrime.psl_of_four_le
#check HasHowlettIsaacsPrime.psl3_of_odd_dvd

#print axioms PSLPrime.exists_order_prime
#print axioms PSLPrime.exists_order_prime_three
#print axioms PSLPrime.exists_extension
#print axioms PSLPrime.gl_order_factor
#print axioms PSLPrime.order_bound
#print axioms PSLPrime.perfect_normalClosure
#print axioms PSLPrime.moves_coset
#print axioms PSLPrime.det_additive
#print axioms PSLPrime.det_dilation
#print axioms PSLPrime.shear_identity
#print axioms PSLPrime.translation_commutator
#print axioms PSLPrime.torus_scale
#print axioms PSLPrime.cyclic_index_of_injective
#print axioms PSLPrime.affine_prime
#print axioms PSLPrime.translation_moves
#print axioms PSLPrime.criterion
#print axioms HasHowlettIsaacsPrime.psl_of_four_le
#print axioms HasHowlettIsaacsPrime.psl3_of_odd_dvd

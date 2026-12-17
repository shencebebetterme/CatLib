/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:52:28 +08:00
-/
import CatLib.RepresentationTheory.Projective.PSLThreePrime
import CatLib.GroupTheory.SolvablePrimeDegree

open CatLib
open scoped MatrixGroups

universe w

example {S : Type*} [Group S] {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 3 ≤ n ∨ n = 2 ∧ 4 ≤ Nat.card F) (e : S ≃* PSL(n,F)) :
    HasHowlettIsaacsPrime.{w} S :=
  .of_mulEquiv e (.psl F hn)

example : HasHowlettIsaacsPrime.{w} PSL(3,ZMod 3) :=
  .psl3 _

#check HasHowlettIsaacsPrime.psl3
#check HasHowlettIsaacsPrime.psl
#check HasHowlettIsaacsPrime.projectiveSpecialLinearGroup

#print axioms HeisenbergDegree.card_ge
#print axioms PSLPrime.translation_generators
#print axioms PSLPrime.prime_field_degree
#print axioms PSLPrime.order_bound_of_le
#print axioms PSLPrime.singer_sylow
#print axioms PSLPrime.singer_prime
#print axioms PSLPrime.singer_criterion
#print axioms PSLPrime.exists_three_prime
#print axioms PSLPrime.order_three_power_lt_sq
#print axioms PSLPrime.prime_of_two_power_succ
#print axioms PSLPrime.semidihedral_card
#print axioms PSLPrime.psl33_sylow
#print axioms Semidihedral.lift_relations
#print axioms Semidihedral.kernel_derived
#print axioms SatisfiesCentralMp.of_derived_preimage
#print axioms SatisfiesCentralMp.of_semidihedral
#print axioms PSLPrime.psl33_multiplier
#print axioms pretransitive_of_prime_degree
#print axioms card_le_of_solvable_prime_degree
#print axioms PSLPrime.psl33_index
#print axioms HasHowlettIsaacsPrime.psl33
#print axioms HasHowlettIsaacsPrime.psl3
#print axioms HasHowlettIsaacsPrime.psl_of_three_le
#print axioms HasHowlettIsaacsPrime.psl
#print axioms HasHowlettIsaacsPrime.projectiveSpecialLinearGroup

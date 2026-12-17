/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:22:39 +08:00
-/
import CatLib.RepresentationTheory.Projective.PSL2Prime

open CatLib
open scoped MatrixGroups

universe w

/-- The isomorphism with PSL₂ may live in a different universe from a simple section. -/
example {S : Type*} [Group S] {F : Type*} [Field F] [Finite F] (hF : 4 ≤ Nat.card F)
    (e : S ≃* PSL(2,F)) : HasHowlettIsaacsPrime.{w} S :=
  .of_mulEquiv e (.psl2 F hF)

#check HasHowlettIsaacsPrime.psl2
#check HasHowlettIsaacsPrime.of_mulEquiv

#print axioms AffineDegree.card_lt
#print axioms PSL2Prime.card_sl_two
#print axioms PSL2Prime.dvd_psl_of_dvd_sl_coprime
#print axioms PSL2Prime.multiplier_of_cyclic_index
#print axioms PSL2Prime.split_order_lt_index
#print axioms PSL2Prime.split_prime
#print axioms PSL2Prime.root_trace
#print axioms PSL2Prime.companion_order
#print axioms PSL2Prime.nonsplit_order
#print axioms PSL2Prime.nonsplit_index_dvd
#print axioms PSL2Prime.nonsplit_multiplier
#print axioms PSL2Prime.prime_order_le_index
#print axioms PSL2Prime.nonsplit_prime
#print axioms PSL2Prime.nine
#print axioms PSL2Prime.order_of_two_power
#print axioms HasHowlettIsaacsPrime.of_mulEquiv
#print axioms HasHowlettIsaacsPrime.psl2

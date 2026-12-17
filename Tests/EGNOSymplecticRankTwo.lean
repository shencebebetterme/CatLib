/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:18:33 +08:00
-/
import CatLib.RepresentationTheory.Projective.SymplecticRankTwo

open CatLib

universe w

example {F : Type*} [Field F] [Finite F] (hq : 2 < Nat.card F) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSymplecticGroup (Fin 2) F) :=
  .psp F (.inr ⟨rfl,hq⟩)

#check HasHowlettIsaacsPrime.rank_two
#check HasHowlettIsaacsPrime.symplectic
#check HasHowlettIsaacsPrime.psp
#print axioms AffineDegree.card_moving
#print axioms AffineDegree.card_succ_lt
#print axioms PSL2Prime.split_order_succ_lt_index
#print axioms SymplecticPrime.fourth_prime
#print axioms SymplecticPrime.fourth_bound
#print axioms SymplecticPrime.odd_index
#print axioms SymplecticPrime.odd_two
#print axioms SymplecticPrime.upper_commute
#print axioms SymplecticPrime.levi_injective
#print axioms SymplecticPrime.levi_normalizes
#print axioms SymplecticPrime.upper_transfer
#print axioms SymplecticPrime.center_trivial
#print axioms SymplecticPrime.unique_fixed
#print axioms SymplecticPrime.even_two
#print axioms HasHowlettIsaacsPrime.rank_two
#print axioms HasHowlettIsaacsPrime.symplectic
#print axioms HasHowlettIsaacsPrime.psp

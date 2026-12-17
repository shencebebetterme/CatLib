/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:12:20 +08:00
-/
import CatLib.RepresentationTheory.Projective.SymplecticPrime

open CatLib

universe w

example {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 3 ≤ n) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSymplecticGroup (Fin n) F) :=
  .psp_of_three_le F hn

#check HasHowlettIsaacsPrime.projectiveSymplecticGroup
#check HasHowlettIsaacsPrime.symplectic_quotient
#print axioms SL2Section.solvable_degree
#print axioms SL2Section.multiplier
#print axioms SL2Section.criterion
#print axioms SL2Section.index_excluded
#print axioms SymplecticPrime.choose_degree
#print axioms SymplecticPrime.block_transpose
#print axioms SymplecticPrime.transferMatrix_mem
#print axioms SymplecticPrime.embedSL2_injective
#print axioms SymplecticPrime.criterion
#print axioms SymplecticPrime.order_dvd
#print axioms SymplecticPrime.extension_section
#print axioms SymplecticPrime.central_quotient
#print axioms SymplecticPrime.dvd_index_of_trace_ne
#print axioms SymplecticPrime.seven_trace
#print axioms SymplecticPrime.seven_square
#print axioms SymplecticPrime.binary_three
#print axioms SymplecticPrime.binary_four
#print axioms HasHowlettIsaacsPrime.symplectic_quotient
#print axioms HasHowlettIsaacsPrime.projectiveSymplecticGroup
#print axioms HasHowlettIsaacsPrime.psp_of_three_le

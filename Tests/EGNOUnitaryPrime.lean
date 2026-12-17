/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:33:52 +08:00
-/
import CatLib.RepresentationTheory.Projective.UnitaryThreePrime

open CatLib Subgroup Matrix

variable {F : Type*} [Field F] [Finite F] [StarRing F]

-- Higher dimensions only need nontriviality of the involution.
example (nt : ∃ x : F, star x ≠ x) :
    HasHowlettIsaacsPrime.{0} (ProjectiveSpecialUnitaryGroup (Fin 6) F) :=
  HasHowlettIsaacsPrime.psu_of_six_le nt le_rfl

-- The concrete group need not use the same underlying type as the section.
example {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (nonab : ¬ IsMulCommutative S) (nt : ∃ x : F, star x ≠ x)
    (e : S ≃* ProjectiveSpecialUnitaryGroup (Fin 3) F) :
    HasHowlettIsaacsPrime.{0} S :=
  HasHowlettIsaacsPrime.of_psu nonab nt le_rfl e

#print axioms fixed_card_conj
#print axioms card_le_of_fused
#print axioms PSLPrime.translation_conj_of_height
#print axioms PSLPrime.translation_conj_basis
#print axioms PSLPrime.solvable_degree
#print axioms CatLib.Unitary.choose_unitary_degree
#print axioms CatLib.Unitary.unitary_order_factor
#print axioms CatLib.Unitary.unitary_small_part
#print axioms CatLib.Unitary.order_dvd_gl
#print axioms CatLib.Unitary.unitary_sylow
#print axioms CatLib.Unitary.unitary_multiplier
#print axioms CatLib.Unitary.hyperbolic_degree
#print axioms CatLib.Unitary.index_of_degree
#print axioms CatLib.Unitary.central_quotient
#print axioms CatLib.Unitary.exists_frobenius
#print axioms CatLib.Unitary.exists_skew
#print axioms CatLib.Unitary.exists_trace
#print axioms CatLib.Unitary.trace_card
#print axioms CatLib.Unitary.exists_diff_norm
#print axioms CatLib.Unitary.reindex_mem
#print axioms CatLib.Unitary.projectiveReindex
#print axioms HasHowlettIsaacsPrime.unitary_of_four_le
#print axioms HasHowlettIsaacsPrime.psu_of_six_le
#print axioms HasHowlettIsaacsPrime.of_small_unitary
#print axioms HasHowlettIsaacsPrime.unitary_three
#print axioms HasHowlettIsaacsPrime.of_psu
#print axioms HasHowlettIsaacsPrime.psu
#print axioms HasHowlettIsaacsPrime.projectiveSpecialUnitaryGroup

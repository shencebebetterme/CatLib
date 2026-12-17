/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:50:38 +08:00
-/
import CatLib.RepresentationTheory.Projective.ElementaryReduction

open CatLib CatLib.ProjectiveRep Subgroup

-- With p = 2, the coprime complement has odd order.
example {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (h : IsCentralType k G) (K P : Subgroup G)
    [K.Normal] [Group.IsNilpotent K] [(K ⊔ P).Normal]
    (cop : ¬ 2 ∣ Nat.card K) (pp : IsPGroup 2 P) :
    IsCentralType k (normalizer (P : Set G)) :=
  h.normalizer_of_not_four_dvd K P cop pp (fun d => cop (dvd_trans (by decide : 2 ∣ 4) d))

#print axioms exists_central_chief_section_le
#print axioms WeightFactor.refl
#print axioms WeightFactor.trans
#print axioms WeightFactor.mul
#print axioms WeightFactor.swap
#print axioms WeightFactor.val
#print axioms InvariantWeight.perm_factors
#print axioms InvariantWeight.word_factor
#print axioms InvariantWeight.paired_factor
#print axioms InvariantWeight.paired_mem
#print axioms InvariantWeight.paired_power
#print axioms InvariantWeight.mem_of_fixed_mod
#print axioms InvariantWeight.commutator_paired_power
#print axioms InvariantWeight.commutator_pow_index
#print axioms InvariantWeight.commutator_sq
#print axioms InvariantWeight.commutator_odd
#print axioms CoprimeWeight.orthogonal_commutator_sq
#print axioms CoprimeWeight.orthogonal_commutator
#print axioms CoprimeWeight.odd_orthogonal_descent
#print axioms CoprimeWeight.smaller_complement
#print axioms CoprimeWeight.orthogonal_descent
#print axioms CoprimeWeight.exists_minimal_failure
#print axioms CoprimeWeight.minimal_chief
#print axioms CoprimeWeight.exponent_and_fixed
#print axioms CoprimeWeight.elementary_full
#print axioms CoprimeWeight.exists_elementary_failure
#print axioms CoprimeWeight.four_dvd_of_failure
#print axioms IsCentralType.normalizer_of_not_four_dvd
#print axioms IsCentralType.ElementaryTwoNormalizers
#print axioms IsCentralType.normalizers_of_elementary_two
#print axioms IsCentralType.isSolvable_of_elementary_two

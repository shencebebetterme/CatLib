/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:09:58 +08:00
-/
import CatLib.RepresentationTheory.Projective.CoprimeNormalizer

open CatLib CatLib.ProjectiveRep Subgroup

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]

-- No restriction on the 2-part of the complement, and no requirement
-- that the p-group act trivially on its center.
example (h : IsCentralType k G) {p : ℕ} [Fact p.Prime] (K P : Subgroup G)
    [K.Normal] [Group.IsNilpotent K] [(K ⊔ P).Normal]
    (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P) :
    IsCentralType k (normalizer (P : Set G)) :=
  h.normalizer_of_coprime K P cop pp

example (m : IsCentralType.MinimalCounterexample k G) :
    Group.IsNilpotent (solvableRadical G) :=
  m.radical_nilpotent

#print axioms InvariantWeight.exists_model
#print axioms WeightModel.space
#print axioms WeightModel.induction
#print axioms WeightModel.mul_mem
#print axioms WeightModel.trace_conj
#print axioms WeightModel.avg_eq
#print axioms WeightModel.avg_commutes
#print axioms WeightModel.sum_on
#print axioms WeightModel.sum_avg
#print axioms WeightModel.exists_avg_ne
#print axioms WeightModel.unit_of_intertwiner
#print axioms WeightModel.exists_implementer
#print axioms WeightModel.Implements.on_space
#print axioms WeightModel.Implements.mul
#print axioms WeightModel.Implements.pow
#print axioms WeightModel.Implements.scalar
#print axioms WeightModel.Implements.scalar_commutator
#print axioms WeightModel.Implements.trace_ne
#print axioms WeightModel.Implements.commute_of_trace
#print axioms WeightModel.Implements.commute_of_regular_power
#print axioms WeightModel.Implements.commute_of_regular_alternative
#print axioms WeightModel.exists_commuting_pair
#print axioms WeightModel.commute_implementer
#print axioms CoprimeWeight.elementary_normalizer
#print axioms CoprimeWeight.normalizer_ramified
#print axioms IsCentralType.elementary_two
#print axioms IsCentralType.normalizer_of_coprime
#print axioms IsCentralType.MinimalCounterexample.radical_nilpotent
#print axioms IsCentralType.isSolvable_of_prime_theorem

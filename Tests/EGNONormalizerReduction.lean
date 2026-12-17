/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:34:21 +08:00
-/
import CatLib.RepresentationTheory.Projective.FullyRamifiedReduction

open CatLib CatLib.ProjectiveRep Subgroup

-- This special case needs neither the simple group classification
-- nor the fully ramified character correspondence.
example {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (h : IsCentralType k G) {p : ℕ} [Fact p.Prime] (K P : Subgroup G)
    [K.Normal] [Group.IsNilpotent K] [(K ⊔ P).Normal]
    (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P) (sq : Squarefree (Nat.card K)) :
    IsCentralType k (normalizer (P : Set G)) :=
  h.normalizer_of_squarefree K P cop pp sq

#print axioms complement_disjoint
#print axioms complement_relIndex
#print axioms normalizer_sup_complement
#print axioms normalizer_inf_complement
#print axioms IsCentralType.MinimalCounterexample.not_centralType_supplement
#print axioms IsCentralType.MinimalCounterexample.exists_fixed
#print axioms IsCentralType.MinimalCounterexample.centralizes_central_subgroup
#print axioms IsCentralType.MinimalCounterexample.center_le_fixed
#print axioms IsCentralType.MinimalCounterexample.failed_normalizer
#print axioms IsCentralType.HasCentralTypeNormalizers
#print axioms IsCentralType.isSolvable_of_normalizers
#print axioms isCentralType_of_subgroup_quotient
#print axioms isCentralType_of_preimage
#print axioms ker_relIndex_preimage
#print axioms nilpotent_preimage
#print axioms coprimeWeight_preimage
#print axioms NoRegularCosets.isSquare
#print axioms CoprimeWeight.exists_square_divisor
#print axioms CoprimeWeight.of_squarefree
#print axioms IsCentralType.FullyRamifiedNormalizers
#print axioms IsCentralType.exists_weight_failure
#print axioms IsCentralType.normalizer_of_squarefree
#print axioms IsCentralType.normalizers_of_fully_ramified
#print axioms IsCentralType.isSolvable_of_fully_ramified

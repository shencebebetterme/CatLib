/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:57 +08:00
-/
import CatLib.RepresentationTheory.Projective.CyclicComponent

open CatLib

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {p : ℕ} [Fact p.Prime]

example (h : IsCentralType k G) (H : Subgroup G) (cop : Nat.Coprime (Nat.card H) H.index) :
    IsCentralType k H := h.of_coprime_index H cop

example (h : IsCentralType k G) (P : Sylow p G) (d : p ∣ Nat.card G) :
    IsCentralType k P ∧ ¬ IsCyclic P := ⟨h.sylow P, h.not_isCyclic_sylow P d⟩

example (h : IsCentralType k G) (E : Subgroup G) [E.Normal] [Group.IsPerfect E]
    (P : Sylow p E) [IsMulCommutative P]
    (out : ¬ p ∣ (MulAut.conj (G := E)).range.index) :
    IsCentralType k P := h.abelian_sylow_perfect_normal E P out

example (h : IsCentralType k G) (E : Subgroup G) [E.Normal] [IsSimpleGroup E]
    (nonab : ¬ IsMulCommutative E) (P : Sylow p E) [IsCyclic P]
    (d : p ∣ Nat.card E) (out : ¬ p ∣ (MulAut.conj (G := E)).range.index) : False :=
  h.excludes_simple_normal E nonab P d out

#print axioms ProjectiveRep.simple_lsmul_surjective
#print axioms ProjectiveRep.finrank_dvd_degree_sq
#print axioms ProjectiveRep.isSimpleRing_of_dvd_degree_sq
#print axioms ProjectiveRep.coinduced
#print axioms ProjectiveRep.cocycle_scalar
#print axioms ProjectiveRep.coinducedShift
#print axioms ProjectiveRep.coinducedAction
#print axioms ProjectiveRep.coinducedEquiv
#print axioms ProjectiveRep.finrank_coinduced
#print axioms ProjectiveRep.restrictedCochain
#print axioms ProjectiveRep.card_dvd_index_mul_degree_sq
#print axioms ProjectiveRep.isSimpleRing_of_hall_basis
#print axioms ProjectiveRep.nondegenerate_restrict_of_coprime
#print axioms IsCentralType.of_coprime_index
#print axioms IsCentralType.sylow
#print axioms ProjectiveRep.multiplier_assoc
#print axioms ProjectiveRep.commutatorScalar_mul
#print axioms ProjectiveRep.commutatorScalar_one
#print axioms ProjectiveRep.commutatorScalar_swap
#print axioms ProjectiveRep.commutatorScalar_pow
#print axioms ProjectiveRep.commutatorScalar_eq_one_of_coprime
#print axioms ProjectiveRep.commutatorCharacter
#print axioms ProjectiveRep.commutatorScalar_perfect
#print axioms ProjectiveRep.commute_of_commutatorScalar_eq_one
#print axioms ProjectiveRep.inner_normal
#print axioms ProjectiveRep.normalizer_power
#print axioms ProjectiveRep.pow_index_mem_of_centralizes
#print axioms ProjectiveRep.commutatorScalar_of_hall_radical
#print axioms ProjectiveRep.commute_of_hall_radical
#print axioms ProjectiveRep.independent_of_joint_eigenvectors
#print axioms ProjectiveRep.independent_projective_operators
#print axioms ProjectiveRep.isSimpleRing_of_separates
#print axioms ProjectiveRep.abelian_component_partner
#print axioms ProjectiveRep.abelian_component_separates
#print axioms ProjectiveRep.nondegenerate_abelian_component
#print axioms IsCentralType.abelian_hall_component
#print axioms IsCentralType.abelian_sylow_perfect_normal
#print axioms IsCentralType.excludes_nonsquare_simple_normal
#print axioms IsCentralType.not_isCyclic
#print axioms IsCentralType.not_isCyclic_sylow
#print axioms IsCentralType.excludes_cyclic_component
#print axioms IsCentralType.dvd_outer_of_cyclic_sylow
#print axioms IsCentralType.excludes_simple_normal

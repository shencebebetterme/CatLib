/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:58:09 +08:00
-/
import CatLib.GroupTheory.CentralMinimalRadical
import CatLib.GroupTheory.NonabelianSylow

open CatLib Subgroup
open scoped IsMulCommutative

variable (G : Type*) [Group G] [Finite G]

example
    (hab : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → IsMulCommutative N)
    (hc : ∀ (A : Subgroup G) (p : ℕ), A.Normal → A ≠ ⊥ → A ≤ solvableRadical G →
      (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K) →
      p.Prime → IsMulCommutative A → (∀ x : A, x ^ p = 1) →
      solvableRadical G ≤ Subgroup.centralizer (A : Set G)) :
    Group.IsNilpotent (solvableRadical G) := by
  have := solvableRadical_isMulCommutative G hab hc
  infer_instance

example (hab : ∀ (P : Subgroup G) (q : ℕ), P.Normal → q.Prime → IsPGroup q P → IsMulCommutative P)
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] : IsMulCommutative N := by
  by_contra hn
  obtain ⟨P, q, hP, hq, hg, ne⟩ := exists_nonabelian_normal_pgroup G N hn
  exact ne (hab P q hP hq hg)

#print axioms exists_nonabelian_normal_pgroup_le
#print axioms exists_nonabelian_normal_pgroup
#print axioms minimal_normal_elementary
#print axioms exists_minimal_normal_elementary
#print axioms commutator_le_norm_ker
#print axioms conjugation_isPGroup
#print axioms coprime_fixed_commutator_eq_one
#print axioms centralizes_coprime_torsion
#print axioms nilpotent_of_coprime_fixed
#print axioms normal_solvable_abelian_of_fixed
#print axioms solvableRadical_isMulCommutative

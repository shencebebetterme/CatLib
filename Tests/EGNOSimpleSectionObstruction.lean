/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:33:53 +08:00
-/
import CatLib.RepresentationTheory.Projective.SimpleSectionObstruction

open CatLib

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

-- Every proper subgroup of a nonabelian simple section is allowed.
-- The condition concerns only the orders of the sections themselves.
example (h : IsCentralType k G)
    (orders : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      IsGroupSection S G → ¬ IsMulCommutative S →
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧
        p ∣ Nat.card S ∧ r ∣ Nat.card S ∧ ¬ p^2 ∣ Nat.card S) :
    Group.IsSolvable G := by
  apply h.isSolvable_of_remaining_sections
  intro S _ _ _ sec obs
  obtain ⟨p,r,hp,hr,lt,dp,dr,sq⟩ := orders S sec obs.nonabelian
  exact (sq (obs.largest p r hp dp hr dr lt)).elim

#print axioms exists_index_exception_pair
#print axioms SimpleSectionObstruction
#print axioms simpleSectionObstruction_of_no_prime
#print axioms IsCentralType.exists_obstructed_section
#print axioms IsCentralType.isSolvable_of_remaining_sections

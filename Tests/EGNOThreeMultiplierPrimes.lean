/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:20:28 +08:00
-/
import CatLib.RepresentationTheory.Projective.ThreeMultiplierPrimes

open CatLib Subgroup

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

-- On each simple section it suffices that no central extension has
-- a nonidentity element in both its kernel and its derived group.
example (h : IsCentralType k G)
    (triv : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → IsGroupSection S G →
      ∀ (H : Type (max u v)) [Group H] [Finite H] (q : H →* S), Function.Surjective q →
        q.ker ≤ center H → q.ker ⊓ commutator H = ⊥) :
    Group.IsSolvable G := by
  apply h.isSolvable_of_section_primes
  intro S _ _ _ nonab sec
  exact HasHowlettIsaacsPrime.of_trivial_multiplier nonab (triv S nonab sec)

#print axioms wielandt_indices
#print axioms satisfiesCp_of_three
#print axioms exists_index_prime
#print axioms HasHowlettIsaacsPrime.of_three
#print axioms HasHowlettIsaacsPrime.of_trivial_multiplier
#print axioms HasHowlettIsaacsPrime.of_three_cyclic
#print axioms IsCentralType.exists_multiplier_obstruction

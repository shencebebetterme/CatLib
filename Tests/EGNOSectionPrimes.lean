import CatLib.RepresentationTheory.Projective.SectionPrimes

open CatLib

universe u v

example {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
    (h : IsCentralType k G)
    (test : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → IsGroupSection S G → HasHowlettIsaacsPrime.{max u v} S) :
    Group.IsSolvable G :=
  h.isSolvable_of_section_primes test

#print axioms IsCentralType.exists_section_without_prime
#print axioms IsCentralType.isSolvable_of_section_primes

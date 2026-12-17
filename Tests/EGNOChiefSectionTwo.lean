/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:43:22 +08:00
-/
import CatLib.GroupTheory.ChiefSectionTwo

open CatLib Subgroup

example {E : Type*} [Group E] [Finite E] {A B G : Subgroup E}
    (ab : A ≤ B) (bg : B ≤ G) (na : G ≤ normalizer (A : Set E))
    (nb : G ≤ normalizer (B : Set E)) (comm : ⁅B, B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C)
    (even : 2 ∣ A.relIndex B) :
    (∀ x ∈ B, x ^ 2 ∈ A) ∧ ∃ n : ℕ, A.relIndex B = 2 ^ n :=
  ⟨chief_section_exponent_two ab bg na nb comm minimal even,
    chief_section_two_power ab bg na nb comm minimal even⟩

#print axioms CatLib.chief_section_exponent_prime
#print axioms CatLib.chief_section_prime_power
#print axioms CatLib.chief_section_exponent_two
#print axioms CatLib.chief_section_two_power

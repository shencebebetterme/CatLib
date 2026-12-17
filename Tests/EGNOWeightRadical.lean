/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:46:02 +08:00
-/
import CatLib.RepresentationTheory.Projective.WeightRadical

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E] {G A K : Subgroup E} {χ : E → kˣ}

example (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (full : ∀ B : Subgroup E, A < B → B ≤ K → G ≤ normalizer (B : Set E) →
      (∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C) →
      NoRegularCosets B A χ)
    (exp : ∀ x ∈ K, x ^ 2 ∈ A) (sq : NoRegularCosets K A χ → IsSquare (A.relIndex K)) :
    ∃ n : ℕ, A.relIndex K = 2 ^ (2*n) :=
  w.relIndex_even_pow_of_exponent ak kg Nat.prime_two exp (sq (w.full_of_minimal ak kg nk ab full))

#print axioms InvariantWeight.mem_radical_iff
#print axioms InvariantWeight.full_of_minimal
#print axioms InvariantWeight.relIndex_pow_of_exponent
#print axioms InvariantWeight.relIndex_even_pow_of_exponent

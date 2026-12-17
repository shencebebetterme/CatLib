/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:26:10 +08:00
-/
import CatLib.RepresentationTheory.Projective.WeightStabilizer

open Subgroup CatLib.ProjectiveRep

variable {E k : Type*} [Group E] [Field k] {G A B P : Subgroup E} {χ φ : E → kˣ}

example [Finite E] (w : InvariantWeight G A χ) (sub : A ≤ B) (le : B ≤ G)
    (normal : G ≤ normalizer (B : Set E))
    (mul : ∀ {a b : E}, a ∈ B → b ∈ B → φ (a*b) = φ a * φ b)
    (agree : ∀ a ∈ A, φ a = χ a)
    (ap : A ≤ P) (pg : P ≤ G) (cop : Nat.Coprime (A.relIndex P) (A.relIndex B))
    (nr : NoRegularCosets G A χ) (card : (Nat.card G : k) ≠ 0) :
    ∃ (J : Subgroup E) (ψ : E → kˣ), B ⊔ P ≤ J ∧ J ≤ G ∧ NoRegularCosets J B ψ := by
  obtain ⟨J, ψ, i, pj⟩ := w.exists_weightInertia_of_coprime sub le normal mul agree ap pg cop
  exact ⟨J, ψ, sup_le i.upper.le pj, i.le, i.noRegularCosets nr card⟩

#print axioms InvariantWeight.pow
#print axioms InvariantWeight.exists_weightInertia
#print axioms InvariantWeight.exists_norm_extension
#print axioms InvariantWeight.exists_invariant_extension
#print axioms InvariantWeight.exists_weightInertia_of_coprime

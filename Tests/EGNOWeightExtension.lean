/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:29:14 +08:00
-/
import CatLib.RepresentationTheory.Projective.WeightExtension
import CatLib.RepresentationTheory.Projective.WeightPairing

open CatLib.ProjectiveRep
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [IsAlgClosed k] {G A B : Subgroup E} {χ : E → kˣ}

example (w : InvariantWeight G A χ) (sub : A ≤ B) (le : B ≤ G) (ab : ⁅B,B⁆ ≤ A)
    (sym : ∀ x ∈ B, ∀ y ∈ B, χ ⁅x,y⁆ = 1) :
    ∃ φ : E → kˣ, (∀ {a b : E}, a ∈ B → b ∈ B → φ (a*b) = φ a * φ b) ∧
      ∀ a ∈ A, φ a = χ a :=
  w.exists_extension sub le ab sym

example (w : InvariantWeight G A χ) (sub : A ≤ B) (le : B ≤ G)
    (norm : G ≤ Subgroup.normalizer (B : Set E)) (ab : ⁅B,B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ Subgroup.normalizer (C : Set E) → A < C → C ≤ B → B ≤ C)
    (reg : ¬ NoRegularCosets B A χ) :
    ∃ φ : E → kˣ, (∀ {a b : E}, a ∈ B → b ∈ B → φ (a*b) = φ a * φ b) ∧
      ∀ a ∈ A, φ a = χ a :=
  w.exists_extension sub le ab ((w.pairing_dichotomy sub le norm ab minimal).resolve_right reg)

#check InvariantWeight.pairing_dichotomy
#check InvariantWeight.exists_extension_of_commutator
#check InvariantWeight.exists_extension
#print axioms InvariantWeight.pairing_dichotomy
#print axioms extend_to_abelian
#print axioms InvariantWeight.exists_extension_of_commutator
#print axioms InvariantWeight.exists_extension

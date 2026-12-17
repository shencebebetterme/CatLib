/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:51:40 +08:00
-/
import CatLib.RepresentationTheory.Projective.CentralAction

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E] {G A K P : Subgroup E}
    {χ : E → kˣ} {p n : ℕ} [Fact p.Prime]

/-- The commutator in the regular-coset test has the opposite order. -/
example (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G) (ap : A ≤ P) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x : E} (hx : x ∈ G) (cen : ∀ t ∈ P, ⁅x,t⁆ ∈ A) : RegularOver K A χ x := by
  intro b hb mem
  have hit : ⁅x,b⁆ ∈ A := commutatorElement_inv b x ▸ A.inv_mem mem
  rw [← commutatorElement_inv x b, w.inv hit,
    w.commutator_central ak kg ap pg nk ab pp cop fixed hx cen hb hit, inv_one]

#print axioms InvariantWeight.factor_conj_of_mem
#print axioms InvariantWeight.central_orbit_factor
#print axioms InvariantWeight.commutator_central_power
#print axioms InvariantWeight.commutator_central

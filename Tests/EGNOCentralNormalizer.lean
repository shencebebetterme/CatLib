/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:54:46 +08:00
-/
import CatLib.RepresentationTheory.Projective.CentralNormalizer

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E]
    {G A K P : Subgroup E} {χ : E → kˣ} {p : ℕ}
    (d : CoprimeWeight G A K P χ p) (ab : ⁅K,K⁆ ≤ A)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)

include d ab fixed

example {x y : E} (hx : x ∈ G ⊓ normalizer (P : Set E)) (hy : y ∈ G)
    (mem : ⁅y,x⁆ ∈ A) (cen : ∀ t ∈ P, ⁅x,t⁆ ∈ A) :
    ∃ h ∈ G ⊓ normalizer (P : Set E), ⁅h,x⁆ ∈ A ∧ χ ⁅y,x⁆ = χ ⁅h,x⁆ :=
  d.exists_normalizer_commutator ab fixed hx hy mem cen

example {x : E} (hx : x ∈ G ⊓ normalizer (P : Set E))
    (reg : RegularOver (G ⊓ normalizer (P : Set E)) A χ x) (ne : x ∉ A) :
    ∃ t ∈ P, ⁅x,t⁆ ∉ A := by
  by_contra! cen
  exact ne (d.mem_of_regular_central ab fixed hx cen reg)

#print axioms CoprimeWeight.exists_normalizer_commutator_of_regular
#print axioms CoprimeWeight.regular_on_complement_of_central
#print axioms CoprimeWeight.exists_normalizer_commutator
#print axioms CoprimeWeight.mem_of_regular_central

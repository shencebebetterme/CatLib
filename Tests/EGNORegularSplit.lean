/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:05:04 +08:00
-/
import CatLib.RepresentationTheory.Projective.RegularSplit

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E] {G A K P : Subgroup E}
    {χ : E → kˣ} {p r : ℕ} [Fact p.Prime]

example (w : InvariantWeight G A χ) (lt : A < K) (kg : K ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (ap : A ≤ P) (pg : P ≤ G) (inter : K ⊓ P = A)
    (pp : A.relIndex P = p ^ r) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x y : E} (hx : x ∈ G ⊓ normalizer (P : Set E)) (hy : y ∈ G ⊓ normalizer (P : Set E))
    (comm : ⁅x,y⁆ ∈ A) :
    ∃ C : Subgroup E, A < C ∧ C ≤ K ∧ NoRegularCosets C A χ ∧
      ∃ m n : ℕ, Odd m ∧ (RegularOver C A χ (x^m * y^n) ∨ RegularOver C A χ (y^m * x^n)) := by
  obtain ⟨B, C, bk, ck, meet, join, _, _, fc, _, _, _, _, _, test⟩ :=
    w.exists_regular_split lt kg nk ab full ap pg inter pp cop fixed hx hy comm
  refine ⟨C, lt_of_le_not_ge (meet.ge.trans inf_le_right) ?_, ck, fc, test⟩
  intro ca
  exact bk.not_ge (join.ge.trans (sup_le le_rfl (ca.trans (meet.ge.trans inf_le_left))))

#print axioms InvariantWeight.regular_on_moved
#print axioms InvariantWeight.exists_regular_split

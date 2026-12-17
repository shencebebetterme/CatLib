/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:58:58 +08:00
-/
import CatLib.RepresentationTheory.Projective.FixedOrthogonal

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E] {G A K Z : Subgroup E}
    {χ : E → kˣ} {p n : ℕ} [Fact p.Prime]

/-- A nontrivial action gives a nontrivial moved factor. -/
example (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (az : A ≤ Z) (zg : Z ≤ G) (inter : K ⊓ Z = A)
    (pp : A.relIndex Z = p ^ n) (cop : ¬ p ∣ A.relIndex K) (move : ¬ ⁅K,Z⁆ ≤ A) :
    ∃ C : Subgroup E, A < C ∧ C ≤ K ∧ NoRegularCosets C A χ ∧
      C ⊓ (G ⊓ normalizer (Z : Set E)) = A := by
  obtain ⟨B, C, _, ck, meet, join, _, _, fc, fixed, hit, _, _⟩ :=
    w.exists_fixed_orthogonal ak kg nk ab full az zg inter pp cop
  refine ⟨C, lt_of_le_not_ge (meet.ge.trans inf_le_right) ?_, ck, fc, hit⟩
  intro ca
  apply move
  apply (InvariantWeight.fixed_eq_iff nk zg inter).mp
  rw [← fixed, ← join, sup_of_le_left (ca.trans (meet.ge.trans inf_le_left))]

#print axioms InvariantWeight.fixed_eq_iff
#print axioms InvariantWeight.fixed_norm
#print axioms InvariantWeight.full_on_fixed
#print axioms InvariantWeight.full_orthogonal_factor
#print axioms InvariantWeight.exists_fixed_orthogonal

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:40:20 +08:00
-/
import CatLib.RepresentationTheory.Projective.WeightComplement

open Subgroup CatLib.ProjectiveRep
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B K : Subgroup E} {χ : E → kˣ}

example [Finite E] (w : InvariantWeight G A χ) (ab : A ≤ B) (bk : B ≤ K)
    (kg : K ≤ G) (nb : G ≤ normalizer (B : Set E)) (nk : G ≤ normalizer (K : Set E))
    (cent : ⁅K,B⁆ ≤ A) (full : NoRegularCosets B A χ) :
    ∃ C : Subgroup E, B ⊓ C = A ∧ B ⊔ C = K ∧ C.relIndex K = A.relIndex B ∧
      ∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1 := by
  obtain ⟨C, _, nc, meet, join, ort⟩ := w.exists_orthogonal ab bk kg nb nk cent full
  refine ⟨C, meet, join, ?_, ort⟩
  rw [← join, sup_comm]
  exact CatLib.CoprimeInertia.relIndex_sup_of_normalizes (bk.trans (kg.trans nc))
    ((inf_comm C B).trans meet)

#print axioms InvariantWeight.weightPairing
#print axioms InvariantWeight.orthogonal
#print axioms InvariantWeight.mem_orthogonal
#print axioms InvariantWeight.normalizes_orthogonal
#print axioms InvariantWeight.orthogonal_index_le
#print axioms InvariantWeight.inf_orthogonal
#print axioms InvariantWeight.exists_orthogonal

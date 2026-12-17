/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:29:43 +08:00
-/
import CatLib.GroupTheory.CoprimeSection

open CatLib Subgroup

variable {E : Type*} [Group E] {G A B K P : Subgroup E}

example (ab : A ≤ B) (bk : B ≤ K) (kg : K ≤ G)
    (ap : A ≤ P) (pg : P ≤ G) (na : G ≤ normalizer (A : Set E))
    (nb : G ≤ normalizer (B : Set E)) (nk : G ≤ normalizer (K : Set E))
    (nj : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (inter : K ⊓ P = A) (kb : ⁅K, B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C)
    (moved : ¬ ⁅P, B⁆ ≤ A) :
    ⁅P, B⁆ ⊔ A = B ∧ B ⊓ (G ⊓ normalizer (P : Set E)) = A :=
  (coprime_section_dichotomy ab bk kg ap pg na nb nk nj inter kb minimal).resolve_left moved

#print axioms CatLib.coprime_section_dichotomy

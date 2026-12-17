/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:29:43 +08:00
-/
import CatLib.GroupTheory.CoprimeInertia
import CatLib.GroupTheory.RelativeFrattini

open Subgroup CatLib CatLib.CoprimeInertia

variable {E : Type*} [Group E] [Finite E] {A B K P J G : Subgroup E} {p n : ℕ}

/-- Apply the index comparison to both the normalizer formula and the
strict decrease used for induction. -/
example [Fact p.Prime] (ab : A < B) (bk : B ≤ K) (bpj : B ⊔ P ≤ J) (jg : J ≤ G)
    (na : G ≤ normalizer (A : Set E)) (nb : G ≤ normalizer (B : Set E))
    (nk : G ≤ normalizer (K : Set E)) (nkp : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (disj : K ⊓ P = A) (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    Nat.Coprime (A.relIndex P) (A.relIndex B) ∧
    J ⊓ normalizer ((B ⊔ P : Subgroup E) : Set E) = B ⊔ (J ⊓ (G ⊓ normalizer (P : Set E))) ∧
    B.relIndex (K ⊓ J) < A.relIndex K := by
  have ap : A ≤ P := disj.ge.trans inf_le_right
  have pg : P ≤ G := le_sup_right.trans (bpj.trans jg)
  have c : ¬ p ∣ P.relIndex (K ⊔ P) := by rwa [relIndex_product pg nk disj]
  obtain ⟨_, _, _, _, _, lt⟩ := descend ab.le bk bpj jg nb nk nkp disj pp cop
  exact ⟨relIndex_coprime ab.le bk pp cop,
    relative_frattini_normalizer ap pp c na jg nb bk bpj, lt ab⟩

#print axioms relIndex_sup_of_normalizes
#print axioms relIndex_coprime
#print axioms product_intersection
#print axioms CatLib.CoprimeInertia.intersection
#print axioms relIndex_product
#print axioms CatLib.CoprimeInertia.relIndex_lt
#print axioms descend

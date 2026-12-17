/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:41:27 +08:00
-/
import CatLib.GroupTheory.OrthogonalNormalizer

open CatLib.OrthogonalNormalizer Subgroup

variable {E : Type*} [Group E] {A B C K P G : Subgroup E}
    [Finite E] {p n : ℕ} [Fact p.Prime]

example (kg : K ≤ G) (pg : P ≤ G)
    (na : G ≤ normalizer (A : Set E)) (nb : G ≤ normalizer (B : Set E))
    (nc : G ≤ normalizer (C : Set E)) (nk : G ≤ normalizer (K : Set E))
    (nkp : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (kp : K ⊓ P = A) (join : B ⊔ C = K)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    {g : E} (hg : g ∈ G) :
    ∃ b ∈ B, ∃ c ∈ C, ∃ h ∈ G ⊓ normalizer (P : Set E), b * (c * h) = g := by
  have ck : C ≤ K := le_sup_right.trans join.le
  obtain ⟨b, hb, u, hu, e⟩ := factor kg pg na nb nc nk nkp kp join pp cop hg
  obtain ⟨c, hc, h, hh, rfl⟩ := factor_normalizer ck kg pg na nc nk kp pp cop hu
  exact ⟨b, hb, c, hc, h, hh, e⟩

example (bk : B ≤ K) (ck : C ≤ K) (pg : P ≤ G)
    (nb : G ≤ normalizer (B : Set E)) (nc : G ≤ normalizer (C : Set E))
    (kp : K ⊓ P = A) (bc : B ⊓ C = A)
    (moved : B ⊓ (G ⊓ normalizer (P : Set E)) = A) :
    B ⊓ (G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)) = A :=
  inf_eq_of_moved bk ck pg nb nc kp bc moved

#print axioms CatLib.OrthogonalNormalizer.normalizer_le
#print axioms CatLib.OrthogonalNormalizer.left_le
#print axioms CatLib.OrthogonalNormalizer.right_le
#print axioms CatLib.OrthogonalNormalizer.inf_eq
#print axioms CatLib.OrthogonalNormalizer.inf_eq_of_moved
#print axioms CatLib.OrthogonalNormalizer.eq_sup
#print axioms CatLib.OrthogonalNormalizer.factor_normalizer
#print axioms CatLib.OrthogonalNormalizer.sup_eq
#print axioms CatLib.OrthogonalNormalizer.factor
#print axioms CatLib.OrthogonalNormalizer.eq_of_fixed

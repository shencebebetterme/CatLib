/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:22:37 +08:00
-/
import CatLib.GroupTheory.RelativeFrattini

open CatLib Subgroup

variable {E : Type*} [Group E] [Finite E] {p n : ℕ} [Fact p.Prime]
    {A B K P G J : Subgroup E}

example (ap : A ≤ P) (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ P.relIndex (K ⊔ P))
    (na : G ≤ normalizer (A : Set E)) (jg : J ≤ G)
    (nb : G ≤ normalizer (B : Set E)) (bk : B ≤ K) (bpj : B ⊔ P ≤ J)
    (nk : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (conj : ∀ x ∈ G, P.map (MulAut.conj x).toMonoidHom ≤ J) :
    let H := G ⊓ normalizer (P : Set E)
    J ⊓ normalizer ((B ⊔ P : Subgroup E) : Set E) = B ⊔ (J ⊓ H) ∧
    J ⊔ H = G ∧ ∀ x ∈ G, ∃ h ∈ H, ∃ j ∈ J, h * j = x := by
  have pj : P ≤ J := le_sup_right.trans bpj
  exact ⟨relative_frattini_normalizer ap pp cop na jg nb bk bpj,
    relative_frattini_sup ap pp cop na jg nk conj pj,
    fun _ hx => relative_frattini_factor ap pp cop na jg nk conj pj hx⟩

#print axioms sup_sylow_of_relIndex_pow
#print axioms exists_mul_mem_normalizer_of_sylow
#print axioms exists_mul_mem_normalizer_of_relIndex
#print axioms relative_frattini_normalizer
#print axioms relative_frattini_factor_inf
#print axioms relative_frattini_factor
#print axioms relative_frattini_sup

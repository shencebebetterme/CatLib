/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:28:44 +08:00
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Prime.Basic

/-! # The coprime configuration at an inertia subgroup

Work inside one ambient group, taking normalizers only relative to G.
For A = K ∩ P and a normal subgroup B between A and K, replace the
configuration G, A, K, P by J, B, K ∩ J, BP. The induction parameter
[K : A] decreases strictly when A < B even when J = G.
-/

public section
namespace CatLib.CoprimeInertia
open Subgroup
open scoped Pointwise

variable {E : Type*} [Group E] {A B K P J G : Subgroup E} {p n : ℕ}

/-- Noether's second isomorphism theorem in terms of relative indices. -/
theorem relIndex_sup_of_normalizes (norm : P ≤ normalizer (K : Set E))
    (disj : K ⊓ P = A) : K.relIndex (K ⊔ P) = A.relIndex P := by
  rw [← disj, inf_relIndex_right, sup_comm]
  have := normal_subgroupOf_of_le_normalizer norm
  have := normal_subgroupOf_sup_of_le_normalizer norm
  exact Nat.card_congr
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient P K norm).toEquiv.symm

/-- The order of B/A is coprime to the order of P/A. -/
theorem relIndex_coprime [hp : Fact p.Prime] (ab : A ≤ B) (bk : B ≤ K)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    Nat.Coprime (A.relIndex P) (A.relIndex B) := by
  rw [pp]
  apply Nat.Coprime.symm
  apply hp.out.coprime_pow_of_not_dvd
  intro h
  apply cop
  rw [← relIndex_mul_relIndex A B K ab bk]
  exact dvd_mul_of_dvd_left h _

/-- The product in the new configuration is the old product intersected
with J. Only P has to normalize K for this equality. -/
theorem product_intersection (bk : B ≤ K) (bpj : B ⊔ P ≤ J)
    (norm : P ≤ normalizer (K : Set E)) :
    (K ⊓ J) ⊔ (B ⊔ P) = (K ⊔ P) ⊓ J := by
  refine le_antisymm (sup_le (inf_le_inf_right _ le_sup_left)
    (le_inf (sup_le_sup_right bk P) bpj)) ?_
  rintro x ⟨hx, hJ⟩
  change x ∈ ((K ⊔ P : Subgroup E) : Set E) at hx
  rw [coe_mul_of_right_le_normalizer_left K P norm] at hx
  obtain ⟨k, hk, u, hu, rfl⟩ := hx
  have pj : P ≤ J := le_sup_right.trans bpj
  have kj : k ∈ J := (J.mul_mem_cancel_right (pj hu)).mp hJ
  exact mul_mem_sup (show k ∈ K ⊓ J from ⟨hk, kj⟩) ((show P ≤ B ⊔ P from le_sup_right) hu)

/-- The two new subgroups intersect exactly in B. -/
theorem intersection (ab : A ≤ B) (bk : B ≤ K) (bpj : B ⊔ P ≤ J)
    (norm : P ≤ normalizer (B : Set E)) (disj : K ⊓ P = A) :
    (K ⊓ J) ⊓ (B ⊔ P) = B := by
  refine le_antisymm ?_ (le_inf (le_inf bk (le_sup_left.trans bpj)) le_sup_left)
  rintro x ⟨⟨hx, _⟩, h⟩
  change x ∈ ((B ⊔ P : Subgroup E) : Set E) at h
  rw [coe_mul_of_right_le_normalizer_left B P norm] at h
  obtain ⟨b, hb, u, hu, rfl⟩ := h
  have ku : u ∈ K := (K.mul_mem_cancel_left (bk hb)).mp hx
  exact B.mul_mem hb (ab (disj ▸ (show u ∈ K ⊓ P from ⟨ku, hu⟩)))

variable [Finite E]

private theorem relIndex_pos (A P : Subgroup E) : 0 < A.relIndex P :=
  Nat.card_pos (α := P ⧸ A.subgroupOf P)

/-- The index of P in the product can be read from K/A, without
assuming normality of P in the product. -/
theorem relIndex_product (pg : P ≤ G) (nk : G ≤ normalizer (K : Set E))
    (disj : K ⊓ P = A) : P.relIndex (K ⊔ P) = A.relIndex K := by
  have ap : A ≤ P := disj.ge.trans inf_le_right
  have ak : A ≤ K := disj.ge.trans inf_le_left
  apply Nat.eq_of_mul_eq_mul_left (relIndex_pos A P)
  rw [relIndex_mul_relIndex A P _ ap le_sup_right,
    ← relIndex_mul_relIndex A K _ ak le_sup_left,
    relIndex_sup_of_normalizes (pg.trans nk) disj, mul_comm]

/-- Passing to a strictly larger base B strictly decreases the index. -/
theorem relIndex_lt (lt : A < B) (bk : B ≤ K) (bj : B ≤ J) :
    B.relIndex (K ⊓ J) < A.relIndex K := by
  have dvd : B.relIndex (K ⊓ J) ∣ B.relIndex K :=
    dvd_of_mul_right_eq _ (relIndex_mul_relIndex B _ K (le_inf bk bj) inf_le_left)
  have pos : 1 < A.relIndex B := lt_of_le_of_ne (relIndex_pos A B)
    (fun e => lt.not_ge (relIndex_eq_one.mp e.symm))
  apply lt_of_le_of_lt (Nat.le_of_dvd (relIndex_pos B K) dvd)
  rw [← relIndex_mul_relIndex A B K lt.le bk]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pos (relIndex_pos B K)

/-- All normalizer and index conditions for the smaller configuration
at an inertia subgroup J containing B and P. -/
theorem descend (ab : A ≤ B) (bk : B ≤ K) (bpj : B ⊔ P ≤ J) (jg : J ≤ G)
    (nb : G ≤ normalizer (B : Set E)) (nk : G ≤ normalizer (K : Set E))
    (nkp : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E)) (disj : K ⊓ P = A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    (K ⊓ J) ⊓ (B ⊔ P) = B ∧
    J ≤ normalizer ((K ⊓ J : Subgroup E) : Set E) ∧
    J ≤ normalizer (((K ⊓ J) ⊔ (B ⊔ P) : Subgroup E) : Set E) ∧
    B.relIndex (B ⊔ P) = p ^ n ∧
    (¬ p ∣ B.relIndex (K ⊓ J)) ∧
    (A < B → B.relIndex (K ⊓ J) < A.relIndex K) := by
  have bj : B ≤ J := le_sup_left.trans bpj
  have pg : P ≤ G := le_sup_right.trans (bpj.trans jg)
  have bp : B ⊓ P = A := le_antisymm ((inf_le_inf_right P bk).trans disj.le)
    (le_inf ab (disj.ge.trans inf_le_right))
  refine ⟨intersection ab bk bpj (pg.trans nb) disj,
    (le_inf (jg.trans nk) le_normalizer).trans inf_normalizer_le_normalizer_inf,
    ?_, (relIndex_sup_of_normalizes (pg.trans nb) bp).trans pp, ?_,
    fun lt => relIndex_lt lt bk bj⟩
  · rw [product_intersection bk bpj (pg.trans nk)]
    exact (le_inf (jg.trans nkp) le_normalizer).trans inf_normalizer_le_normalizer_inf
  · intro d
    apply cop
    rw [← relIndex_mul_relIndex A B K ab bk,
      ← relIndex_mul_relIndex B (K ⊓ J) K (le_inf bk bj) inf_le_left]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _

end CatLib.CoprimeInertia

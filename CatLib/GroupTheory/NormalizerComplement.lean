/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:12:43 +08:00
-/
module

public import Mathlib.GroupTheory.Sylow

/-! # Normalizers for the coprime step of Howlett–Isaacs

For a normal product of a normal p′-subgroup K and a p-group P,
Frattini's argument gives a supplement to K. The intersection with K
is exactly the fixed-point subgroup for P acting on K.
-/

public section
namespace CatLib

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [prime : Fact p.Prime]
    {K P : Subgroup G} [K.Normal] (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P)

include cop pp

omit [K.Normal] in
/-- The coprime factors have trivial intersection. -/
theorem complement_disjoint : K ⊓ P = ⊥ := by
  apply Disjoint.eq_bot
  apply disjoint_of_coprime_natCard
  obtain ⟨n, card⟩ := IsPGroup.iff_card.mp pp
  rw [card]
  exact prime.out.coprime_pow_of_not_dvd cop

/-- The index of P in the product is the order of its complement. -/
theorem complement_relIndex : P.relIndex (K ⊔ P) = Nat.card K := by
  have sep := complement_disjoint cop pp
  have kp := K.relIndex_mul_card (K ⊔ P)
  have pk := P.relIndex_mul_card (K ⊔ P)
  have eq := K.relIndex_mul_card P
  rw [sep, card_bot, mul_one] at eq
  rw [inf_of_le_left le_sup_left, relIndex_sup_left, eq] at kp
  rw [inf_of_le_left le_sup_right, ← kp, mul_comm (Nat.card P)] at pk
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos pk

/-- Frattini's argument in the coprime product. -/
theorem normalizer_sup_complement [(K ⊔ P).Normal] :
    normalizer (P : Set G) ⊔ K = ⊤ := by
  let M := K ⊔ P
  have sub : P ≤ M := le_sup_right
  have gp := pp.of_equiv (subgroupOfEquivOfLe sub).symm
  have idx : ¬ p ∣ (P.subgroupOf M).index := by
    change ¬ p ∣ P.relIndex (K ⊔ P)
    rwa [complement_relIndex cop pp]
  have fr := Sylow.normalizer_sup_eq_top (gp.toSylow idx)
  rw [IsPGroup.toSylow_coe, subgroupOf_map_subtype, inf_of_le_left sub] at fr
  change normalizer (P : Set G) ⊔ (K ⊔ P) = ⊤ at fr
  rwa [← sup_assoc, sup_of_le_left (le_normalizer.trans le_sup_left)] at fr

/-- The normalizer cuts out exactly the fixed points on K. -/
theorem normalizer_inf_complement :
    K ⊓ normalizer (P : Set G) = K ⊓ centralizer (P : Set G) := by
  refine le_antisymm ?_ (inf_le_inf_left _ (centralizer_le_normalizer _))
  rintro x ⟨hx, hn⟩
  refine ⟨hx, mem_centralizer_iff.mpr fun y hy => ?_⟩
  have h : y * x * y⁻¹ * x⁻¹ ∈ K ⊓ P := by
    constructor
    · exact K.mul_mem (Subgroup.Normal.conj_mem inferInstance _ hx y) (K.inv_mem hx)
    · rw [mul_assoc y x, mul_assoc y]
      exact P.mul_mem hy ((mem_normalizer_iff.mp hn y⁻¹).mp (P.inv_mem hy))
  rw [complement_disjoint cop pp, mem_bot] at h
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

end CatLib

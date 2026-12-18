/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:45:34 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Frequencies

/-! # Real waves with at most three nonzero coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {p n : ℕ} {s : Finset (Fin p)} {u b : Fin p → ℂ}

private theorem separate (prime : p.Prime) (hp : 5 ≤ p) {z : ℂ} (root : z^p = 1) (ne : z ≠ 1) :
    z ≠ conj z := by
  have prim := isPrimitiveRoot_of_mem_nthRootsFinset prime
    ((mem_nthRootsFinset prime.pos _).mpr root) ne
  intro eq
  apply prim.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega)
  rw [sq,show z*z = z*conj z by rw [← eq],Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one root prime.ne_zero,one_pow,Complex.ofReal_one]

theorem three_terms (hn : 0 < n) (prime : p.Prime) (hp : 5 ≤ p)
    (root : ∀ i, u i ^ p = 1) (inj : Function.Injective u) (um : ∀ i, u i ∈ R n)
    (bm : ∀ i, b i ∈ R n) (nz : ∀ i ∈ s, b i ≠ 0) (card : s.card ≤ 3)
    (real : ∀ k < p, (10 ≤ p → k ≠ 0) → conj (wave s u b k) = wave s u b k)
    (bound : ∀ σ : Aut, ∀ k < p, (10 ≤ p → k ≠ 0) → ‖σ (wave s u b k)‖ ≤ 76/33)
    (k₀ : ℕ) (big : 2 < ‖wave s u b k₀‖) :
    ∀ i ∈ s, u i = 1 := by
  intro i hi
  by_contra ne
  have pair (l) (hl : l ∈ s) :=
    partner prime.pos root inj real (by omega) hl (nz l hl)
  obtain ⟨j,hj,uj,bj⟩ := pair i hi
  have ji : j ≠ i := fun e => separate prime hp (root i) ne (e ▸ uj)
  have hj' := mem_erase.mpr ⟨ji,hj⟩
  let t := (s.erase i).erase j
  have small : t.card ≤ 1 := by
    rw [show t = _ from rfl,card_erase_of_mem hj',card_erase_of_mem hi]
    omega
  have rest (l) (hl : l ∈ t) : conj (u l) = u l ∧ conj (b l) = b l := by
    obtain ⟨lj,h⟩ := mem_erase.mp hl
    obtain ⟨li,ls⟩ := mem_erase.mp h
    obtain ⟨m,hm,em,bm⟩ := pair l ls
    have mi : m ≠ i := by
      intro e
      apply lj
      apply inj
      rw [uj,← e,em,starRingEnd_self_apply]
    have mj : m ≠ j := by
      intro e
      apply li
      apply inj
      apply Complex.conjAe.injective
      exact (em.symm.trans (congrArg u e)).trans uj
    have mt : m ∈ t := mem_erase.mpr ⟨mj,mem_erase.mpr ⟨mi,hm⟩⟩
    have eq := card_le_one.mp small m mt l hl
    subst m
    exact ⟨em.symm,bm.symm⟩
  let c := ∑ l ∈ t, b l
  have cm : c ∈ R n := sum_mem fun l _ => bm l
  have cr : conj c = c := by
    rw [show c = ∑ l ∈ t, b l from rfl,map_sum]
    exact sum_congr rfl fun l hl => (rest l hl).2
  have form (k : ℕ) : wave s u b k = c + u i ^k * b i + conj (u i ^k * b i) := by
    have e : ∑ l ∈ t, u l ^ k * b l = c := by
      refine sum_congr rfl fun l hl => ?_
      have one : u l = 1 := by
        by_contra h
        exact separate prime hp (root l) h (rest l hl).1.symm
      simp [one]
    rw [wave,← add_sum_erase _ _ hi,← add_sum_erase _ _ hj',e,uj,bj,map_mul,map_pow]
    ring
  have prim := isPrimitiveRoot_of_mem_nthRootsFinset prime
    ((mem_nthRootsFinset prime.pos _).mpr (root i)) ne
  obtain ⟨zero,unit⟩ := pair_rigidity hn cm cr (bm i) (nz i hi) prim prime hp (fun σ k hk ok => by
    have h := bound σ k hk ok
    rw [form,map_add,map_add,← conj_comm hn (mul_mem (pow_mem (um i) k) (bm i)),map_mul,map_pow] at h
    exact h)
  rw [form,zero,zero_add] at big
  apply big.not_ge
  refine (norm_add_le _ _).trans ?_
  simp [unit,Complex.norm_eq_one_of_pow_eq_one (root i) prime.ne_zero]
  norm_num

end CatLib.CyclotomicMean

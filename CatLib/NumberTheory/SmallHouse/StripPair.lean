/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:05:05 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.FiveTerms
public import CatLib.NumberTheory.SmallHouse.ThreeTerms

/-! # Removing conjugate pairs from a real Fourier expansion -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {p : ℕ} {s : Finset (Fin p)} {u b : Fin p → ℂ}

def Paired (s : Finset (Fin p)) (u b : Fin p → ℂ) :=
  ∀ i ∈ s, ∃ j ∈ s, u j = conj (u i) ∧ b j = conj (b i)

theorem real_frequency (prime : p.Prime) (hp : 5 ≤ p) {z : ℂ} (root : z^p = 1)
    (real : conj z = z) : z = 1 := by
  by_contra ne
  have prim := isPrimitiveRoot_of_mem_nthRootsFinset prime
    ((mem_nthRootsFinset prime.pos _).mpr root) ne
  exact prim.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega)
    (square_fixed real (Complex.norm_eq_one_of_pow_eq_one root prime.ne_zero))

theorem Paired.strip (paired : Paired s u b) (prime : p.Prime) (hp : 5 ≤ p)
    (root : ∀ i, u i ^ p = 1) (inj : Function.Injective u) (card : 2 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ t : Finset (Fin p),
      IsPrimitiveRoot (u i) p ∧ u j = conj (u i) ∧ b j = conj (b i) ∧
      t ⊆ s ∧ i ∉ t ∧ j ∉ t ∧ t.card + 2 = s.card ∧ Paired t u b ∧
      ∀ k, (wave s u b k).re = tone (u i) (b i) k + (wave t u b k).re := by
  have ex : ∃ i ∈ s, u i ≠ 1 := by
    by_contra! h
    have : s.card ≤ 1 := card_le_one.mpr fun i hi j hj => inj ((h i hi).trans (h j hj).symm)
    omega
  obtain ⟨i,hi,ne⟩ := ex
  obtain ⟨j,hj,uj,bj⟩ := paired i hi
  have prim := isPrimitiveRoot_of_mem_nthRootsFinset prime
    ((mem_nthRootsFinset prime.pos _).mpr (root i)) ne
  have ji : j ≠ i := fun e => ne (real_frequency prime hp (root i) (by rw [← uj,e]))
  have hj' := mem_erase.mpr ⟨ji,hj⟩
  let t := (s.erase i).erase j
  refine ⟨i,hi,j,hj,t,prim,uj,bj,(erase_subset _ _).trans (erase_subset _ _),
    by simp [t],by simp [t],?_,?_,?_⟩
  · unfold t
    rw [card_erase_of_mem hj',card_erase_of_mem hi]
    omega
  · intro l hl
    obtain ⟨lj,h⟩ := mem_erase.mp hl
    obtain ⟨li,ls⟩ := mem_erase.mp h
    obtain ⟨m,hm,em,bm⟩ := paired l ls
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
    exact ⟨m,mem_erase.mpr ⟨mj,mem_erase.mpr ⟨mi,hm⟩⟩,em,bm⟩
  · intro k
    rw [wave,← add_sum_erase _ _ hi,← add_sum_erase _ _ hj',uj,bj,← map_pow,← map_mul]
    simp only [Complex.add_re,Complex.conj_re,tone,wave,t]
    ring

theorem four_five (prime : p.Prime) (hp : 17 ≤ p) (root : ∀ i, u i ^ p = 1)
    (inj : Function.Injective u) (paired : Paired s u b) (unit : ∀ i ∈ s, ‖b i‖ = 1)
    (size : s.card = 4 ∨ (s.card = 5 ∧ ∀ i ∈ s, ∀ j ∈ s, b i = b j))
    (bound : ∀ k < p, k ≠ 0 → ‖wave s u b k‖ ≤ 76/33) : False := by
  have large : 4 ≤ s.card := by omega
  obtain ⟨i,hi,j,hj,t,pi,uj,bj,ts,it,jt,ct,pt,f⟩ :=
    paired.strip prime (by omega) root inj (by omega)
  obtain ⟨l,hl,_,_,r,pl,_,_,rt,_,_,cr,pr,g⟩ := pt.strip prime (by omega) root inj (by omega)
  have modes : Modes p (u i) (u l) := by
    refine ⟨prime,by omega,pi,pl,fun e => it ((inj e).symm ▸ hl),?_⟩
    intro e
    apply jt
    have inv : u l = (u i)⁻¹ := eq_inv_of_mul_eq_one_right e
    rw [Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (root i) prime.ne_zero),← uj] at inv
    exact inj inv ▸ hl
  have abs (k) (hk : k < p) (ne : k ≠ 0) := (Complex.abs_re_le_norm _).trans (bound k hk ne)
  rcases size with four|⟨five,eq⟩
  · apply modes.four_impossible hp (unit i hi) (unit l (ts hl))
    intro k hk ne
    have h := abs k hk ne
    rw [f,g,card_eq_zero.mp (show r.card = 0 by omega)] at h
    simpa [wave] using h
  obtain ⟨m,rfl⟩ := card_eq_one.mp (show r.card = 1 by omega)
  have mr : m ∈ ({m} : Finset (Fin p)) := mem_singleton_self _
  obtain ⟨d,hd,ud,_⟩ := pr m mr
  rw [mem_singleton] at hd
  subst d
  have um := real_frequency prime (by omega) (root m) ud.symm
  have bi : conj (b i) = b i := bj.symm.trans (eq j hj i hi)
  have sign := sq_eq_sq_iff_eq_or_eq_neg.mp ((square_fixed bi (unit i hi)).trans (one_pow 2).symm)
  apply modes.five_impossible hp
  intro k hk ne
  have h := abs k hk ne
  rw [f,g,eq l (ts hl) i hi] at h
  have term : wave {m} u b k = b i := by simp [wave,um,eq m (ts (rt mr)) i hi]
  rw [term] at h
  rcases sign with z|z
  · rw [z] at h
    rwa [show (1:ℝ) + (tone (u i) 1 k + tone (u l) 1 k) =
      tone (u i) 1 k + (tone (u l) 1 k + (1:ℂ).re) by simp; ring]
  · rw [z] at h
    rw [← abs_neg]
    simp only [tone,mul_neg,mul_one,Complex.neg_re,Complex.one_re] at h ⊢
    convert h using 2
    ring

end CatLib.CyclotomicMean.Harmonic

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:28:48 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Constant
public import CatLib.NumberTheory.SmallHouse.Seventeen

/-! # Reading conjugate pairs simultaneously in all embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {N p : ℕ} {s : Finset (Fin p)} {u b : Fin p → ℂ}

theorem Paired.peel (paired : Paired s u b) (prime : p.Prime) (hp : 5 ≤ p)
    (root : ∀ i, u i ^ p = 1) (inj : Function.Injective u)
    (pos : 0 < N) (mem : ∀ i, b i ∈ R N) (card : 2 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ t : Finset (Fin p),
      IsPrimitiveRoot (u i) p ∧ u j = conj (u i) ∧ b j = conj (b i) ∧
      t ⊆ s ∧ i ∉ t ∧ j ∉ t ∧ t.card + 2 = s.card ∧ Paired t u b ∧
      (∀ f : ℂ → ℝ, ∑ l ∈ s, f (b l) = f (b i) + f (conj (b i)) + ∑ l ∈ t, f (b l)) ∧
      ∀ (σ : Aut) k, (σ (wave s u b k)).re =
        tone (σ (u i)) (σ (b i)) k + (σ (wave t u b k)).re := by
  obtain ⟨i,hi,j,hj,t,pi,uj,bj,ts,it,jt,ct,pt,_⟩ := paired.strip prime hp root inj card
  have ne : i ≠ j := by
    rintro rfl
    exact pi.ne_one prime.one_lt (real_frequency prime hp (root i) uj.symm)
  have no : i ∉ insert j t := by simp [ne,it]
  have e : insert i (insert j t) = s :=
    eq_of_subset_of_card_le (insert_subset hi (insert_subset hj ts))
      (by rw [card_insert_of_notMem no,card_insert_of_notMem jt]; omega)
  refine ⟨i,hi,j,hj,t,pi,uj,bj,ts,it,jt,ct,pt,?_,?_⟩
  · intro f
    rw [← e,sum_insert no,sum_insert jt,bj,add_assoc]
  intro σ k
  rw [← e,wave,sum_insert no,sum_insert jt,uj,bj,← map_pow,← map_mul,
    map_add,map_add,← conj_comm (Nat.mul_pos pos prime.pos)
      (mul_mem (pow_mem (ring_mono (dvd_mul_left _ _) (root_mem (root i))) _)
        (ring_mono (dvd_mul_right _ _) (mem i)))]
  simp only [wave,tone,Complex.add_re,Complex.conj_re]
  rw [map_mul,map_pow]
  ring

theorem Paired.last (paired : Paired s u b) (prime : p.Prime) (hp : 5 ≤ p)
    (root : ∀ i, u i ^ p = 1) (mem : ∀ i, b i ∈ R N) (card : s.card ≤ 1) :
    ∃ c ∈ R N, conj c = c ∧
      (∀ f : ℂ → ℝ, ∑ l ∈ s, f (b l) = f c + ((s.card:ℝ)-1)*f 0) ∧
      ∀ k, wave s u b k = c := by
  rcases Nat.eq_zero_or_pos s.card with h|h
  · rw [card_eq_zero.mp h]
    exact ⟨0,zero_mem _,map_zero _,by simp,by simp [wave]⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨j,hj,r,e⟩ := paired i (mem_singleton_self _)
  rw [mem_singleton] at hj
  subst j
  have ui := real_frequency prime hp (root i) r.symm
  exact ⟨b i,mem _,e.symm,by simp,by simp [wave,ui]⟩


theorem Paired.two (paired : Paired (supportOf b) u b) (prime : p.Prime) (hp : 11 ≤ p)
    (root : ∀ i, u i ^ p = 1) (inj : Function.Injective u)
    (pos : 0 < N) (mem : ∀ i, b i ∈ R N)
    (lo : 4 ≤ (supportOf b).card) (hi : (supportOf b).card ≤ 5) :
    ∃ U V a d c : ℂ, Modes p U V ∧ a ∈ R N ∧ d ∈ R N ∧ c ∈ R N ∧
      a ≠ 0 ∧ d ≠ 0 ∧ conj c = c ∧
      (∀ f : ℂ → ℝ, ∑ i, f (b i) = f a + f (conj a) + f d + f (conj d) + f c +
        ((p:ℝ)-5)*f 0) ∧
      ∀ (σ : Aut) k, (σ (wave (supportOf b) u b k)).re =
        tone (σ U) (σ a) k + tone (σ V) (σ d) k + (σ c).re := by
  obtain ⟨i,hi',j,_,t,pi,uj,_,ts,it,jt,ct,pt,f,z⟩ :=
    paired.peel prime (by omega) root inj pos mem (by omega)
  obtain ⟨l,hl,_,_,r,pl,_,_,_,_,_,cr,pr,g,y⟩ := pt.peel prime (by omega) root inj pos mem (by omega)
  obtain ⟨c,mc,rc,ff,zz⟩ := pr.last prime (by omega) root mem (by omega)
  have modes : Modes p (u i) (u l) := by
    refine ⟨prime,hp,pi,pl,fun e => it ((inj e).symm ▸ hl),?_⟩
    intro e
    apply jt
    have inv : u l = (u i)⁻¹ := eq_inv_of_mul_eq_one_right e
    rw [Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (root i) prime.ne_zero),← uj] at inv
    exact inj inv ▸ hl
  refine ⟨u i,u l,b i,b l,c,modes,mem _,mem _,mc,(mem_filter.mp hi').2,
    (mem_filter.mp (ts hl)).2,rc,?_,?_⟩
  · intro F
    have miss (m) (h : m ∈ (supportOf b)ᶜ) : F (b m) = F 0 := by
      rw [show b m = 0 by simpa [supportOf] using h]
    rw [← sum_add_sum_compl (supportOf b),f,g,ff,sum_congr (s₁ := (supportOf b)ᶜ) rfl miss,
      sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _),Fintype.card_fin,← ct,← cr]
    push_cast
    ring
  intro σ k
  rw [z,y,zz,add_assoc]

end CatLib.CyclotomicMean.Harmonic

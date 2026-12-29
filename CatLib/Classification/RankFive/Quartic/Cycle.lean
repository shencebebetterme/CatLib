/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:50:02 +08:00
-/
module

public import CatLib.Classification.RankFive.Quartic.Orbit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The regular orbit and its cyclic order

The Perron weight is strictly smallest. In a four-element orbit all
four weights are therefore distinct. A row stabilizer fixes the Perron
weight as well, so any element moving 0 acts without fixed points on
the orbit. Two different double transpositions would force two equal
reciprocal-column entries, leaving only the four-cycle case.
-/

@[expose] public section
namespace CatLib.RankFive.OrdinaryMatrix

variable {m : DescentMatrix} (M : OrdinaryMatrix m)
  (fixed : ∀ σ, m.π σ 4 = 4) (full : ∀ i, i ≠ 4 → ∃ σ, m.π σ 0 = i)

include full in
private lemma weight_inj (i j : Fin 5) (hi : i ≠ 4) (eq : m.x i = m.x j) : i = j := by
  obtain ⟨σ,rfl⟩ := full i hi
  have e : m.x 0 = m.x (m.π σ⁻¹ j) := by
    apply Complex.ofReal_injective
    have h := congrArg (fun x : ℝ => σ⁻¹ (x : ℂ)) eq
    simp only [m.xaction,map_inv,show (m.π σ)⁻¹ (m.π σ 0) = 0 from (m.π σ).symm_apply_apply 0] at h
    simpa only [map_inv] using h
  have h0 : m.π σ⁻¹ j = 0 := by
    by_contra ne
    exact (m.xmin _ ne).ne e
  rw [← h0, map_inv]
  exact (m.π σ).apply_symm_apply _

include M full in
private lemma derangement (σ : ℂ ≃ₐ[ℚ] ℂ) (hσ : m.π σ 0 ≠ 0)
    (i : Fin 5) (hi : i ≠ 4) : m.π σ i ≠ i := by
  intro eq
  obtain ⟨τ,hτ⟩ := full i hi
  obtain ⟨j,hj⟩ := (m.π τ).surjective 0
  have h := M.conjugate_weight τ j
  rw [hτ,hj] at h
  have e := congrArg σ h
  rw [map_mul,map_pow,M.action,m.xaction,m.xaction,eq,h] at e
  exact (m.xmin _ hσ).ne (Complex.ofReal_injective e)

include fixed full in
private lemma root_distinct (i j : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (ne : i ≠ j) :
    M.root i ≠ M.root j := by
  intro h
  apply ne
  apply weight_inj full i j hi
  rw [← M.root_weight fixed full i hi, ← M.root_weight fixed full j hj,h]

include M fixed full in
private lemma exists_noninvolution :
    ∃ σ, m.π σ (m.π σ 0) ≠ 0 := by
  by_contra! h
  obtain ⟨σ,hσ⟩ := full 1 (by decide)
  obtain ⟨τ,hτ⟩ := full 2 (by decide)
  have s0 : m.π σ 0 ≠ 0 := by rw [hσ]; decide
  have t0 : m.π τ 0 ≠ 0 := by rw [hτ]; decide
  have s1 : m.π σ 1 = 0 := by rw [← hσ,h]
  have t2 : m.π τ 2 = 0 := by rw [← hτ,h]
  have s (i : Fin 5) (h0 : i ≠ 0) (h1 : i ≠ 1) (h4 : i ≠ 4) :
      m.π σ i ≠ 0 ∧ m.π σ i ≠ 1 ∧ m.π σ i ≠ 4 ∧ m.π σ i ≠ i := by
    exact ⟨by rw [← s1]; exact (m.π σ).injective.ne h1,
      by rw [← hσ]; exact (m.π σ).injective.ne h0,
      by rw [← fixed σ]; exact (m.π σ).injective.ne h4,M.derangement full σ s0 i h4⟩
  have t (i : Fin 5) (h0 : i ≠ 0) (h2 : i ≠ 2) (h4 : i ≠ 4) :
      m.π τ i ≠ 0 ∧ m.π τ i ≠ 2 ∧ m.π τ i ≠ 4 ∧ m.π τ i ≠ i := by
    exact ⟨by rw [← t2]; exact (m.π τ).injective.ne h2,
      by rw [← hτ]; exact (m.π τ).injective.ne h0,
      by rw [← fixed τ]; exact (m.π τ).injective.ne h4,M.derangement full τ t0 i h4⟩
  have s2 : m.π σ 2 = 3 := by have := s 2 (by decide) (by decide) (by decide); omega
  have s3 : m.π σ 3 = 2 := by have := s 3 (by decide) (by decide) (by decide); omega
  have t1 : m.π τ 1 = 3 := by have := t 1 (by decide) (by decide) (by decide); omega
  have t3 : m.π τ 3 = 1 := by have := t 3 (by decide) (by decide) (by decide); omega
  have a := M.correlation fixed full σ s0
  have b := M.correlation fixed full τ t0
  rw [hσ,s1,s2,s3] at a
  rw [hτ,t1,t2,t3] at b
  have eq : (M.root 0 - M.root 3) * (M.root 1 - M.root 2) = 0 := by
    linear_combination a / 2 - b / 2
  exact mul_ne_zero (sub_ne_zero.mpr
    (M.root_distinct fixed full 0 3 (by decide) (by decide) (by decide)))
    (sub_ne_zero.mpr (M.root_distinct fixed full 1 2 (by decide) (by decide) (by decide))) eq

private lemma reindex (i j k : Fin 5)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (fi : i ≠ 4) (fj : j ≠ 4) (fk : k ≠ 4)
    (ij : j ≠ i) (ik : k ≠ i) (jk : k ≠ j)
    (f : Fin 5 → ℝ) : f 0 + f 1 + f 2 + f 3 = f 0 + f i + f j + f k := by
  have h : ({i,j,k} : Finset (Fin 5)) = {1,2,3} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have e := congrArg (fun s : Finset (Fin 5) => ∑ t ∈ s, f t) h
  simp [ij.symm,ik.symm,jk.symm] at e
  linear_combination -e

include M fixed full in
/-- A four-cycle with both of its nontrivial correlation equations. -/
lemma cyclic_data :
    ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (i j k : Fin 5),
      m.π σ 0 = i ∧ m.π σ i = j ∧ m.π σ j = k ∧
      i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ 4 ∧ j ≠ 4 ∧ k ≠ 4 ∧
      m.x 0 + m.x i + m.x j + m.x k + m.x 4 = 1 ∧
      (M.root 0 + M.root j) * (M.root i + M.root k) = -1 ∧
      2 * M.root 0 * M.root j + 2 * M.root i * M.root k = -1 := by
  obtain ⟨σ,h⟩ := M.exists_noninvolution fixed full
  let p := m.π σ
  let i := p 0
  let j := p i
  have f4 : p 4 = 4 := fixed σ
  have e0 : p 0 = i := rfl
  have ei : p i = j := rfl
  have hj : j ≠ 0 := h
  have hi : i ≠ 0 := by
    intro eq
    apply hj
    exact (congrArg p eq).trans eq
  have fi : i ≠ 4 := (p.injective.ne (by decide : (0:Fin 5) ≠ 4)).trans_eq f4
  have fj : j ≠ 4 := (p.injective.ne fi).trans_eq f4
  have ij : j ≠ i := p.injective.ne hi
  have aux : ∀ a b : Fin 5, ∃ c : Fin 5, c ≠ 0 ∧ c ≠ 4 ∧ c ≠ a ∧ c ≠ b := by decide
  obtain ⟨k,hk,fk,ik,jk⟩ := aux i j
  have ek : p k = 0 := by
    have ki : p k ≠ i := p.injective.ne hk
    have kj : p k ≠ j := p.injective.ne ik
    have kk : p k ≠ k := M.derangement full σ hi k fk
    have k4 : p k ≠ 4 := (p.injective.ne fk).trans_eq f4
    omega
  have ej : p j = k := by
    have j0 : p j ≠ 0 := (p.injective.ne jk.symm).trans_eq ek
    have ji : p j ≠ i := p.injective.ne hj
    have jj : p j ≠ j := p.injective.ne ij
    have j4 : p j ≠ 4 := (p.injective.ne fj).trans_eq f4
    omega
  have sum := reindex i j k hi hj hk fi fj fk ij ik jk
  refine ⟨σ,i,j,k,e0,ei,ej,hi,hj,hk,fi,fj,fk,?_,?_,?_⟩
  · have eq := m.xsum
    rw [Fin.sum_univ_five,sum m.x] at eq
    exact eq
  · have eq := M.correlation fixed full σ hi
    rw [sum (fun x => M.root x * M.root (p x)),e0,ei,ej,ek] at eq
    linear_combination eq
  · have h2 : m.π (σ * σ) 0 ≠ 0 := by
      rw [map_mul,Equiv.Perm.mul_apply]
      exact hj
    have eq := M.correlation fixed full (σ * σ) h2
    simp only [map_mul,Equiv.Perm.mul_apply] at eq
    rw [sum (fun x => M.root x * M.root (p (p x))),e0,ei,ej,ek] at eq
    linear_combination eq

end CatLib.RankFive.OrdinaryMatrix

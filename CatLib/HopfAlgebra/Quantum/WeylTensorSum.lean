/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:58:27 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylOffDiagonalSum

/-! # Finite reindexing for the Weyl operator on a tensor product

First replace the raising order and its coproduct split by the two
individual raising orders. For fixed orders, the split of the lowering
order is parametrized by a single signed offset from the reflected degrees.
-/

@[expose] public section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Finset
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [AddCommMonoid V]

theorem sum_split {A B N : ℕ} (hN : A+B ≤ N) (f : ℕ → ℕ → V)
    (hf : ∀ a b, A < a ∨ B < b → f a b = 0) :
    (∑ t ∈ range (N+1), ∑ p ∈ antidiagonal t, f p.1 p.2) =
      ∑ a ∈ range (A+1), ∑ b ∈ range (B+1), f a b := by
  rw [sum_sigma', ← sum_product']
  let S := (range (N+1)).sigma (fun t => antidiagonal t)
  let P (p : Σ _ : ℕ, ℕ × ℕ) := p.2.1 ≤ A ∧ p.2.2 ≤ B
  have e : ∑ p ∈ S, f p.2.1 p.2.2 = ∑ p ∈ S.filter P, f p.2.1 p.2.2 := by
    symm
    refine sum_subset (filter_subset _ _) fun p hp hp' => ?_
    rw [mem_filter, and_iff_right hp] at hp'
    exact hf _ _ (by unfold P at hp'; omega)
  rw [e]
  refine sum_bij' (fun p _ => p.2) (fun p _ => ⟨p.1+p.2,p⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, P] at hp
    simp only [mem_product, mem_range]
    omega
  · rintro ⟨a,b⟩ hp
    simp only [mem_product, mem_range] at hp
    simp only [mem_filter, S, mem_sigma, mem_range, mem_antidiagonal, P, and_true]
    omega
  · rintro ⟨t,a,b⟩ hp
    simp only [mem_filter, S, mem_sigma, mem_antidiagonal] at hp
    simp [hp.1.2]
  · intros; rfl
  · intros; rfl

theorem sum_offset {M : ℕ} {m l : ℤ} (hm : m ≤ M) (hl : l ≤ M)
    (f : ℕ → ℕ → V) (g : ℤ → V)
    (h : ∀ (u : ℤ) (r s : ℕ), (r : ℤ) = m+u → (s : ℤ) = l-u → f r s = g u)
    (hg : ∀ u, m+u < 0 ∨ l-u < 0 → g u = 0) :
    (if 0 ≤ m+l then ∑ p ∈ antidiagonal (m+l).toNat, f p.1 p.2 else 0) =
      ∑ u ∈ Icc (-(M : ℤ)) M, g u := by
  split
  · let I := Icc (-(M : ℤ)) M
    let P (u : ℤ) := 0 ≤ m+u ∧ 0 ≤ l-u
    have e : ∑ u ∈ I, g u = ∑ u ∈ I.filter P, g u := by
      symm
      refine sum_subset (filter_subset _ _) fun u hu hu' => ?_
      rw [mem_filter, and_iff_right hu] at hu'
      exact hg _ (by unfold P at hu'; omega)
    rw [e]
    refine sum_bij' (fun p _ => (p.1 : ℤ)-m)
      (fun u _ => ((m+u).toNat,(l-u).toNat)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_antidiagonal] at hp
      simp only [mem_filter, I, mem_Icc, P]
      omega
    · intro u hu
      simp only [mem_filter, P] at hu
      rw [mem_antidiagonal]
      omega
    · intro p hp
      rw [mem_antidiagonal] at hp
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · intro u hu
      simp only [mem_filter, P] at hu
      dsimp
      omega
    · intro p hp
      rw [mem_antidiagonal] at hp
      exact h _ _ _ (by omega) (by omega)
  · symm
    exact sum_eq_zero fun u _ => hg u (by omega)

theorem sum_nonpositive (M : ℕ) (f : ℤ → V) (hf : ∀ u > 0, f u = 0) :
    ∑ u ∈ Icc (-(M : ℤ)) M, f u = ∑ n ∈ range (M+1), f (-n) := by
  have e : ∑ u ∈ Icc (-(M : ℤ)) M, f u = ∑ u ∈ Icc (-(M : ℤ)) 0, f u := by
    symm
    refine sum_subset (Icc_subset_Icc le_rfl (by omega)) fun u hu hu' => ?_
    simp only [mem_Icc] at hu hu'
    exact hf u (by omega)
  rw [e]
  symm
  refine sum_bij' (fun n _ => -(n : ℤ)) (fun u _ => (-u).toNat) ?_ ?_ ?_ ?_ ?_
  all_goals intro x hx; simp only [mem_Icc, mem_range] at *
  all_goals omega

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl

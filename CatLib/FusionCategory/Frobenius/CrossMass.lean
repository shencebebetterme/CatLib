/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:49:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointMass
public import Mathlib.Basic.Complex.Basic

/-! # The mass formula for two commuting weighted partitions

A row of either kernel is the index of the block times its indicator.
We use the global mass as normalization, avoiding any division by
individual block masses or an assumption of positivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.Cross
open Finset
open scoped Classical
variable {ι α β : Type*} [Fintype ι] (d : ι → ℂ)
    (p : ι → α) (q : ι → β) (k l : ι → ℕ)

def kernel (p : ι → α) (k : ι → ℕ) (i j : ι) : ℂ :=
  if p j = p i then k i else 0

def product (i j : ι) : ℂ :=
  ∑ t, kernel p k i t * d t ^ 2 * kernel q l t j

def cell (i : ι) : Set ι := {j | p j = p i ∧ q j = q i}

def block (i : ι) : Set ι := {j | ∃ t, p t = p i ∧ q j = q t}

theorem row {D : ℂ} (hk : ∀ i, D = k i * mass d {j | p j = p i}) (i : ι) :
    ∑ t, kernel p k i t * d t ^ 2 = D := by
  rw [hk i,mass,sum_filter,mul_sum]
  exact sum_congr rfl fun t _ => by simp [kernel,ite_mul,mul_ite]

theorem formula {D : ℂ} (nz : D ≠ 0)
    (hk : ∀ i, D = k i * mass d {j | p j = p i})
    (hl : ∀ i, D = l i * mass d {j | q j = q i})
    (comm : ∀ i j, product d p q k l i j = product d q p l k i j) (i : ι) :
    D^2 = k i * (l i : ℂ) * mass d (cell p q i) * mass d (block p q i) := by
  have diag : product d p q k l i i = k i * (l i : ℂ) * mass d (cell p q i) := by
    rw [product,mass,sum_filter,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases a : p t = p i
    · by_cases b : q t = q i
      · have h := hl t
        rw [b] at h
        have eq := mul_right_cancel₀ (right_ne_zero_of_mul ((hl i).symm.trans_ne nz))
          (h.symm.trans (hl i))
        simp only [kernel,cell,Set.mem_ofPred_eq,a,b,eq,ite_true,and_self]
        ring
      simp [kernel,cell,a,b,Ne.symm b]
    simp [kernel,cell,a]
  have value (j : ι) : product d p q k l i j =
      if j ∈ block p q i then product d p q k l i i else 0 := by
    split
    · next h =>
      obtain ⟨t,a,b⟩ := h
      have step : product d p q k l i j = product d p q k l i t := by
        simp only [product,kernel,b]
      rw [step,comm,comm i i]
      simp only [product,kernel,a]
    next h =>
      apply sum_eq_zero
      intro t _
      by_cases a : p t = p i
      · have b : q j ≠ q t := fun e => h ⟨t,a,e⟩
        simp [kernel,b]
      simp [kernel,a]
  rw [← diag]
  calc
    D^2 = ∑ t, kernel p k i t * d t ^ 2 * D := by rw [← sum_mul,row d p k hk,sq]
    _ = ∑ j, product d p q k l i j * d j ^ 2 := by
      simp only [product,sum_mul]
      rw [sum_comm (s := univ) (t := univ) (f := fun j t =>
        kernel p k i t * d t ^ 2 * kernel q l t j * d j ^ 2)]
      refine sum_congr rfl fun t _ => ?_
      rw [← row d q l hl t,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [mass,sum_filter,mul_sum]
      exact sum_congr rfl fun j _ => by rw [value j,ite_mul,zero_mul,mul_ite,mul_zero]

end CatLib.Frobenius.Tower.Cross

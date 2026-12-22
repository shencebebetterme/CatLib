/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:13:12 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionGraph

/-! # Affine coordinates when all comarks equal one -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}
local notation "J" => Fin (t.rank+1)
local notation "L" => Weight t k

def affineLabel (a : L) : J → ℤ := Fin.cases ((k : ℤ) - ((∑ i, a.val i : ℕ) : ℤ))
  (fun i => a.val i)

theorem affine_succ (a : L) (i : Fin t.rank) : affineLabel a i.succ = a.degree i := by
  simp [affineLabel, Weight.degree]

theorem affine_nonneg (a : L) (i : J) : 0 ≤ affineLabel a i := by
  cases i using Fin.cases with
  | zero =>
    simp only [affineLabel,Fin.cases_zero,sub_nonneg,Nat.cast_le]
    exact le_trans (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left _ (t.comark_pos i))) a.property
  | succ i => simp [affineLabel]

theorem affine_sum (a : L) : ∑ i, affineLabel a i = k := by
  rw [Fin.sum_univ_succ]
  simp [affineLabel]

theorem tail_eq {n : ℕ} {a b : Fin (n+1) → ℤ} (s : ∑ i, a i = ∑ i, b i)
    (h : ∀ i : Fin n, a i.succ = b i.succ) : a = b := by
  have summation : ∑ i : Fin n, a i.succ = ∑ i : Fin n, b i.succ := sum_congr rfl fun i _ => h i
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,summation] at s
  ext i
  cases i using Fin.cases
  · omega
  · apply h

theorem affine_inj : Function.Injective (affineLabel (t := t) (k := k)) := by
  intro a b h
  apply Weight.degree_injective
  ext i
  simpa only [affine_succ] using congrFun h i.succ

theorem affine_exists (hc : ∀ i, t.comark i = 1) (a : J → ℤ) (p : ∀ i, 0 ≤ a i) (s : ∑ i, a i = k) :
    ∃ b : L, affineLabel b = a := by
  let b : Fin t.rank → ℕ := fun i => (a i.succ).toNat
  have bound : t.level b ≤ k := by
    rw [Fin.sum_univ_succ] at s
    apply Int.ofNat_le.mp
    simp only [level,hc,one_mul,Nat.cast_sum,b,Int.toNat_of_nonneg (p _)]
    exact le_trans (le_add_of_nonneg_left (p 0)) s.le
  refine ⟨⟨b,bound⟩,tail_eq ((affine_sum _).trans s.symm) ?_⟩
  intro i
  simp [affineLabel,b,Int.toNat_of_nonneg (p _)]


end CatLib.WZW

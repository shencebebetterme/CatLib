/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # Rank-eight mixed Gram calculation

With eight columns, the sum of rows 1, 2 and 3 has squared norm ten.
At least one entry of this nonnegative integral vector must vanish. The
linear relations then force all rows except the root to vanish there.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model
open Matrix
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private def eightGram : Matrix (Fin 8) (Fin 8) ℤ := !![
  4,4,0,0,0,0,0,0;
  4,8,0,0,0,0,0,0;
  0,0,1,0,0,1,1,1;
  0,0,0,1,1,1,1,2;
  0,0,0,1,1,1,1,2;
  0,0,1,1,1,2,2,3;
  0,0,1,1,1,2,2,3;
  0,0,1,2,2,3,3,5]

private theorem zero_of_norm_ten {J : Type*} [Fintype J] (card : Fintype.card J = 8)
    (p : J → ℤ) (nn : ∀ j, 0 ≤ p j) (norm : p ⬝ᵥ p = 10) :
    ∃ j, p j = 0 := by
  by_contra! ne
  have gap (j) : 0 ≤ p j * p j - 1 := by
    have h : 0 < p j := (nn j).lt_of_ne (Ne.symm (ne j))
    nlinarith
  have total : ∑ j, (p j * p j - 1) = 2 := by
    rw [Finset.sum_sub_distrib]
    change p ⬝ᵥ p - _ = _
    simp [norm, card]
  have one (j) : p j = 1 := by
    have b := (Finset.single_le_sum (f := fun i => p i * p i - 1)
      (fun i _ => gap i) (Finset.mem_univ j)).trans_eq total
    have h : 0 < p j := (nn j).lt_of_ne (Ne.symm (ne j))
    nlinarith
  simp [one] at total

private theorem eight_column {J : Type*} [Fintype J] (card : Fintype.card J = 8)
    (F : Matrix (Fin 8) J ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (g : ∀ i k, F i ⬝ᵥ F k = eightGram i k) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    ∃ j, ∀ i, F i j = if i = 0 then 1 else 0 := by
  have four : F 4 = F 3 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  have five : F 5 = F 2 + F 3 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, g]
    decide +kernel
  have six : F 6 = F 5 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  have seven : F 7 = F 5 + F 3 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, g]
    decide +kernel
  let p := F 1 + F 2 + F 3
  have sq : p ⬝ᵥ p = 10 := by
    simp only [p, add_dotProduct, dotProduct_add, g]
    decide +kernel
  obtain ⟨j, z⟩ := zero_of_norm_ten card p
    (fun j => add_nonneg (add_nonneg (nn 1 j) (nn 2 j)) (nn 3 j)) sq
  have others (i : Fin 8) (ne : i ≠ 0) : F i j = 0 := by
    have a := nn 1 j
    have b := nn 2 j
    have c := nn 3 j
    simp only [p, Pi.add_apply] at z
    have d := congrFun four j
    have e := congrFun five j
    have f := congrFun six j
    have h := congrFun seven j
    simp only [Pi.add_apply] at e h
    fin_cases i <;> simp at ne ⊢ <;> omega
  have pos : 0 < F 0 j := by
    obtain ⟨i, hi⟩ := dom j
    have iz : i = 0 := Classical.byContradiction fun n => hi (others i n)
    subst i
    exact (nn 0 j).lt_of_ne (Ne.symm hi)
  let q := F 0 + F 0 - F 1
  have qq : q ⬝ᵥ q = 8 := by
    simp only [q, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, g]
    decide +kernel
  have bound : q j * q j ≤ 8 :=
    (Finset.single_le_sum (f := fun i => q i * q i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ j)).trans_eq qq
  simp only [q, Pi.sub_apply, Pi.add_apply, others 1 (by decide)] at bound
  refine ⟨j, fun i => ?_⟩
  split
  · subst i; nlinarith
  · exact others _ ‹_›

/-- Both mixed Grams force a root when the eight simple bimodules are
all represented. -/
theorem root_column_eight (r : Model) (rank : r.rank = 8)
    {J : Type*} [Fintype J] (card : Fintype.card J = 8)
    (F : Matrix (Fin r.rank) J ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = r.leftGram) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    ∃ j, ∀ i, F i j = if i = r.root then 1 else 0 := by
  have cases : r = .r8 ∨ r = .r8' :=
    (show ∀ q : Model, q.rank = 8 → q = .r8 ∨ q = .r8' from by
      intro q; cases q <;> decide) _ rank
  rcases cases with rfl | rfl
  · have eq : ∀ i j : Fin 8, r8.leftGram i j = eightGram i j := by decide +kernel
    exact eight_column card F nn (fun i k =>
      (congrArg (fun T : Matrix (Fin 8) (Fin 8) ℤ => T i k) gram).trans (eq i k)) dom
  · have eq : ∀ i j : Fin 8, r8'.leftGram i j = eightGram i j := by decide +kernel
    exact eight_column card F nn (fun i k =>
      (congrArg (fun T : Matrix (Fin 8) (Fin 8) ℤ => T i k) gram).trans (eq i k)) dom

end CatLib.MoritaClassification.Actions.Model

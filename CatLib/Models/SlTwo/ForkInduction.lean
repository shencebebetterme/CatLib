/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:05:05 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralGram
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # Counting columns in the D-type induction matrix

The Gram matrix is the identity plus the reflection of the level alcove.
Reflected rows coincide. On half the alcove the supports are disjoint,
with two constituents at the fixed point and one everywhere else.
-/

@[expose] public section
namespace CatLib.IntegralGram
open Matrix

theorem reflection_card {k : ℕ} (even : Even k)
    {J : Type*} [Fintype J] (M : Matrix (Fin (k+1)) J ℤ)
    (gram : ∀ i j, (M * Mᵀ) i j =
      (if i=j then 1 else 0) + if i.val + j.val = k then 1 else 0)
    (pos : ∀ i j, 0 ≤ M i j) (dom : ∀ j, ∃ i, M i j ≠ 0) :
    Fintype.card J = k / 2 + 2 := by
  classical
  let c : Fin (k+1) := ⟨k / 2, by omega⟩
  have cv : c.val = k / 2 := rfl
  rw [Nat.even_iff] at even
  have diag (i) : ∑ j, M i j * M i j = 1 + if i=c then 1 else 0 := by
    change (M * Mᵀ) i i = _
    rw [gram,ite_eq_left rfl]
    split_ifs <;> omega
  have reflect (i l : Fin (k+1)) (e : i.val + l.val = k) : M i = M l := by
    have g (a b) : M a ⬝ᵥ M b = _ := gram a b
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,g,g,g,g]
    split_ifs <;> omega
  have col (j : J) : ∑ i ∈ Finset.Iic c, M i j * M i j = 1 := by
    obtain ⟨i,hi⟩ : ∃ i, i ≤ c ∧ M i j ≠ 0 := by
      obtain ⟨l,hl⟩ := dom j
      by_cases b : l ≤ c
      · exact ⟨l,b,hl⟩
      · let i : Fin (k+1) := ⟨k-l.val,by omega⟩
        refine ⟨i,by change k-l.val ≤ c.val; omega,?_⟩
        rwa [reflect i l (by dsimp [i]; omega)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_Iic.mpr hi.1)]
    · have b := (Finset.single_le_sum (f := fun j => M i j * M i j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq (diag i)
      have u : M i j ≤ 1 := by
        by_contra! h
        have t : 2 ≤ M i j := by omega
        have d := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) t
        split at b <;> omega
      have e : M i j = 1 := by have := pos i j; omega
      rw [e,one_mul]
    · intro l hl hli
      have b := (Finset.single_le_sum (f := fun j => M l j * M i j)
        (fun _ _ => mul_nonneg (pos _ _) (pos _ _)) (Finset.mem_univ j)).trans_eq (gram l i)
      have lc := Finset.mem_Iic.mp hl
      rw [ite_eq_right hli,ite_eq_right (show l.val+i.val ≠ k by omega),zero_add] at b
      have z := (mul_eq_zero.mp (le_antisymm b (mul_nonneg (pos _ _) (pos _ _)))).resolve_right hi.2
      rw [z,zero_mul]
  have count : (Fintype.card J : ℤ) = (k / 2 + 1 : ℕ) + (1:ℤ) := by
    calc
      _ = ∑ j, ∑ i ∈ Finset.Iic c, M i j * M i j := by simp [col]
      _ = ∑ i ∈ Finset.Iic c, (1 + if i=c then (1:ℤ) else 0) := by
        rw [Finset.sum_comm]; simp only [diag]
      _ = _ := by simp [Finset.sum_add_distrib,Fin.card_Iic,cv]
  omega

end CatLib.IntegralGram

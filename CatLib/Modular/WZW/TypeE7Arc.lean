/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:36:23 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Parents
public import CatLib.Modular.WZW.TypeE7Position

/-! # Order of the E₇ shifts on a separating arc

For each newly reached non-leading letter other than 11 we compare
the other allowed positive shifts with it. Componentwise comparison
in simple-root coordinates suffices except at the fork of the diagram.
-/

@[expose] public section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
variable {k l : ℕ}

private theorem comparison : ∀ (i j : Fin 28), (i.val ≤ 6 ∨ i = 12) → j ≠ 0 → j ≠ i →
    ((∀ m, simpleCoeff j m ≤ simpleCoeff i m) ∧ (∃ m, simpleCoeff j m < simpleCoeff i m)) ∨
    (2 ≤ i.val ∧ eps j 6 < 0) ∨ (3 ≤ i.val ∧ eps j 5 < 0) ∨
    (4 ≤ i.val ∧ eps j 4 < 0) ∨ (5 ≤ i.val ∧ eps j 3 < 0) ∨
    (i = 12 ∧ eps j 2 < 0) ∨
    (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 12 ∧ j = 6) ∨ (i = 6 ∧ j = 12) := by
  decide +kernel

theorem position_lt (a : Fin 7 → ℕ) (i j : Fin 28)
    (h : ∀ m, simpleCoeff j m ≤ simpleCoeff i m) (e : ∃ m, simpleCoeff j m < simpleCoeff i m) :
    position a j < position a i := by
  have he (r : Fin 28) : position a r = ∑ m, simpleCoeff r m * ((a m : ℤ)+1) := by
    simp [position,twicePair,Fin.sum_univ_succ,add_assoc]
  rw [he,he]
  apply Finset.sum_lt_sum
  · exact fun m _ => mul_le_mul_of_nonneg_right (h m) (by positivity)
  obtain ⟨m,hm⟩ := e
  exact ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_right hm (by positivity)⟩

theorem position_other (a : Weight .E₇ k) (x : Weight .E₇ l) (i j : Fin 28)
    (hi : i ∈ newIndices a) (hi0 : i ≠ 0) (hi11 : i ≠ 11)
    (h : x.degree = a.degree + eps j) (hj : j ≠ 0) (hj' : j ≠ i) :
    position a.val j < position a.val i ∨
    (position a.val j = position a.val i ∧
      ((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 12 ∧ j = 6))) ∨
    (i = 12 ∧ j = 6 ∧ a.val 1 = 1) := by
  have hm := newIndices_bound a i hi
  have e (m : Fin 7) : (x.val m : ℤ) = (a.val m : ℤ) + eps j m := congrFun h m
  have hp (m : Fin 7) (h : eps j m < 0) : 0 < a.val m := by have := e m; omega
  rw [mem_newIndices] at hi
  rcases comparison i j (by omega) hj hj' with
    ⟨h,e⟩|⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (position_lt _ _ _ h e)
  · have := hp 6 u; omega
  · have := hp 5 u; omega
  · have := hp 4 u; omega
  · have := hp 3 u; omega
  · have := hp 2 u; omega
  · have := hp 1 (by decide)
    norm_num [position,twicePair,simpleCoeff] at hi ⊢
    omega
  · have := hp 2 (by decide)
    norm_num [position,twicePair,simpleCoeff] at hi ⊢
    omega
  · have := hp 1 (by decide)
    norm_num [position,twicePair,simpleCoeff] at hi ⊢
    omega
  · have := hp 0 (by decide)
    norm_num [position,twicePair,simpleCoeff] at hi ⊢
    omega

end CatLib.WZW.TypeE7

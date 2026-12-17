/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:44:59 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Auxiliary

/-! # The three additional E₇ products used by reversal -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

theorem first_neighbor (p : ℕ) (a : L) (ha : a.val = ![p,0,1,0,0,0,0])
    (l : Layer hk (E₇.level a.val)) :
    Solved hk a := by
  have lev := a.property
  rw [level_eq,ha] at lev
  norm_num at lev
  have odd : E₇.level a.val % 2 = 1 := by norm_num [level_eq,ha]
  have da := l.odd hk a rfl odd
  refine solved_auxiliary hk a l da 5 (by simp [ha]) ?_ ?_ ?_
  · intro x i he hi hi'
    have mask : ∀ i : Fin 28, 0 ≤ eps i 1 → 0 ≤ eps i 3 → 0 ≤ eps i 4 → 0 ≤ eps i 5 → 0 ≤ eps i 6 →
        i = 0 ∨ i = 5 ∨ i = 12 ∨ i = 16 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := up_coordinate a x i he j hj
    have ht : i = 0 ∨ i = 5 ∨ i = 12 ∨ i = 16 := mask i
      (u 1 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 5 (by simp [ha])) (u 6 (by simp [ha]))
    constructor
    · rcases ht with rfl|rfl|rfl|rfl <;>
        first | exact (hi rfl).elim | exact (hi' rfl).elim |
          (norm_num [position,twicePair,simpleCoeff,ha]; omega)
    intro hlt
    omega
  · intro c i he hl
    exact l.odd hk c hl odd
  · intro c i he hl
    have mask : ∀ i : Fin 28, 12 ≤ i.val → eps i 1 ≤ 0 → eps i 3 ≤ 0 → eps i 4 ≤ 0 → eps i 5 ≤ 0 → eps i 6 ≤ 0 →
        i = 19 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := down_coordinate a c i he j hj
    have ht : i = 19 := mask i (down_index a c i he hl)
      (u 1 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 5 (by simp [ha])) (u 6 (by simp [ha]))
    refine ⟨l.odd hk c hl odd,?_⟩
    subst i
    norm_num [ha,gap,position,twicePair,simpleCoeff,shiftedLevel,
        show E₇.dualCoxeter = 18 by decide]; omega

theorem second_neighbor (p : ℕ) (a : L) (ha : a.val = ![p,1,0,0,0,0,1])
    (l : Layer hk (E₇.level a.val)) (high : 30 < k)
    (b : L) (hb : b.val = ![p,0,1,0,0,0,0]) (sb : Solved hk b) :
    Solved hk a := by
  have lev := a.property
  rw [level_eq,ha] at lev
  norm_num at lev
  have odd : E₇.level a.val % 2 = 1 := by norm_num [level_eq,ha]; omega
  have da := l.odd hk a rfl odd
  have db := l.odd hk b (by norm_num [level_eq,ha,hb]) odd
  refine solved_auxiliary hk a l da 1 (by simp [ha]) ?_ ?_ ?_
  · intro x i he hi hi'
    have mask : ∀ i : Fin 28, 0 ≤ eps i 2 → 0 ≤ eps i 3 → 0 ≤ eps i 4 → 0 ≤ eps i 5 →
        i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 19 ∨ i = 24 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := up_coordinate a x i he j hj
    have ht : i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 19 ∨ i = 24 := mask i
      (u 2 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 5 (by simp [ha]))
    constructor
    · rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact (hi rfl).elim | exact (hi' rfl).elim |
          (norm_num [position,twicePair,simpleCoeff,ha]; omega)
    intro hlt
    have hm : i = 6 ∨ i = 11 := by omega
    rcases hm with rfl|rfl
    · refine early_known hk b x db sb 0 ?_ (by simp [newIndices,hb]) (by decide)
      rw [he]
      ext z
      change Fin 7 at z
      fin_cases z <;> norm_num [Weight.degree,ha,hb,eps]
    · refine early_known hk b x db sb 5 ?_ (by simp [newIndices,hb]) (by decide)
      rw [he]
      ext z
      change Fin 7 at z
      fin_cases z <;> norm_num [Weight.degree,ha,hb,eps]
  · intro c i he hl
    exact l.odd hk c hl odd
  · intro c i he hl
    have mask : ∀ i : Fin 28, 12 ≤ i.val → eps i 2 ≤ 0 → eps i 3 ≤ 0 → eps i 4 ≤ 0 → eps i 5 ≤ 0 →
        i = 12 ∨ i = 26 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := down_coordinate a c i he j hj
    have ht : i = 12 ∨ i = 26 := mask i (down_index a c i he hl)
      (u 2 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 5 (by simp [ha]))
    refine ⟨l.odd hk c hl odd,?_⟩
    rcases ht with rfl|rfl <;>
      norm_num [ha,gap,position,twicePair,simpleCoeff,shiftedLevel,
        show E₇.dualCoxeter = 18 by decide] <;> omega

theorem fork_neighbor (a : L) (ha : a.val = ![1,0,0,0,0,1,0])
    (l : Layer hk (E₇.level a.val))
    (b : L) (hb : b.val = ![2,0,0,0,0,0,0]) (sb : Solved hk b) :
    Solved hk a := by
  have lev := a.property
  rw [level_eq,ha] at lev
  norm_num at lev
  have da : Accurate a := l.accurate hk a le_rfl (preferred_lt a (by simp [ha]))
  have db : Accurate b := l.accurate hk b (by norm_num [level_eq,ha,hb]) (preferred_lt b (by simp [hb]))
  refine solved_auxiliary hk a l da 2 (by simp [ha]) ?_ ?_ ?_
  · intro x i he hi hi'
    have mask : ∀ i : Fin 28, 0 ≤ eps i 1 → 0 ≤ eps i 2 → 0 ≤ eps i 3 → 0 ≤ eps i 4 → 0 ≤ eps i 6 →
        i = 0 ∨ i = 2 ∨ i = 10 ∨ i = 12 ∨ i = 17 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := up_coordinate a x i he j hj
    have ht : i = 0 ∨ i = 2 ∨ i = 10 ∨ i = 12 ∨ i = 17 := mask i
      (u 1 (by simp [ha])) (u 2 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 6 (by simp [ha]))
    constructor
    · rcases ht with rfl|rfl|rfl|rfl|rfl <;>
        first | exact (hi rfl).elim | exact (hi' rfl).elim |
          (norm_num [position,twicePair,simpleCoeff,ha])
    intro hlt
    have hm : i = 10 := by omega
    rcases hm with rfl
    · refine early_known hk b x db sb 0 ?_ (by simp [newIndices,hb]) (by decide)
      rw [he]
      ext z
      change Fin 7 at z
      fin_cases z <;> norm_num [Weight.degree,ha,hb,eps]
  · intro c i he hl
    apply l.accurate hk c hl.le
    apply preferred_lt
    have mask : ∀ i : Fin 28, 0 ≤ eps i 1 → 0 ≤ eps i 2 → 0 ≤ eps i 3 → 0 ≤ eps i 4 → 0 ≤ eps i 6 →
        i = 0 ∨ i = 2 ∨ i = 10 ∨ i = 12 ∨ i = 17 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := up_coordinate a c i he j hj
    have ht : i = 0 ∨ i = 2 ∨ i = 10 ∨ i = 12 ∨ i = 17 := mask i
      (u 1 (by simp [ha])) (u 2 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 6 (by simp [ha]))
    have le := down_index c a i he hl.symm
    have e₅ : (c.val 5 : ℤ) = (a.val 5 : ℤ) + eps i 5 := congrFun he 5
    have e₂ : (c.val 2 : ℤ) = (a.val 2 : ℤ) + eps i 2 := congrFun he 2
    have hj : i = 12 ∨ i = 17 := by omega
    rcases hj with rfl|rfl <;> norm_num [ha,eps] at e₅ e₂ <;> omega
  · intro c i he hl
    have mask : ∀ i : Fin 28, 12 ≤ i.val → eps i 1 ≤ 0 → eps i 2 ≤ 0 → eps i 3 ≤ 0 → eps i 4 ≤ 0 → eps i 6 ≤ 0 →
        i = 24 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := down_coordinate a c i he j hj
    have ht : i = 24 := mask i (down_index a c i he hl)
      (u 1 (by simp [ha])) (u 2 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 6 (by simp [ha]))
    refine ⟨?_,?_⟩
    · subst i
      apply l.accurate hk c hl.le
      apply preferred_lt
      have e : (a.val 0 : ℤ) = (c.val 0 : ℤ) + eps 24 0 := congrFun he 0
      norm_num [ha,eps] at e
      omega
    subst i
    norm_num [ha,gap,position,twicePair,simpleCoeff,shiftedLevel,
        show E₇.dualCoxeter = 18 by decide]; omega

end CatLib.WZW.TypeE7

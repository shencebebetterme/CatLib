/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:04:17 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGPhase
public import CatLib.Modular.WZW.TypeGInduction

/-! # Separation of positive G₂ vector steps from the diagonal

The three exponents, in decreasing order, lie strictly between zero
and the order of the phase minus one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) (a : Weight .G₂ k)

theorem position_bounds (j : Fin 3) :
    0 < position a.val j ∧ position a.val j + 1 < 3*G₂.shiftedLevel k := by
  have h := a.property
  rw [level_eq] at h
  rw [shiftedLevel, show G₂.dualCoxeter = 4 by decide]
  fin_cases j <;> simp [position] <;> omega

theorem letter_injective : Function.Injective (letter k a.val) := by
  intro i j h
  rw [letter_eq, letter_eq] at h
  have hi := position_bounds k a i
  have hj := position_bounds k a j
  have e := (v_primitive k).pow_inj (by omega) (by omega) h
  fin_cases i <;> fin_cases j <;> simp [position] at e ⊢ <;> omega

theorem letter_ne_one (j : Fin 3) : letter k a.val j ≠ 1 := by
  rw [letter_eq]
  obtain ⟨hp,hl⟩ := position_bounds k a j
  exact (v_primitive k).pow_ne_one_of_pos_of_lt hp.ne' (by omega)

theorem letter_bounds : letter k a.val 1 ≠ 1 ∧ letter k a.val 2 ≠ 1 ∧
    letter k a.val 1 ≠ letter k a.val 2 ∧ ∀ j, v k * letter k a.val j ≠ 1 := by
  refine ⟨letter_ne_one k a 1, letter_ne_one k a 2, (letter_injective k a).ne (by decide),?_⟩
  intro j
  rw [letter_eq, ← pow_succ']
  exact (v_primitive k).pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero _) (position_bounds k a j).2

end CatLib.WZW.TypeG

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:09:31 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFPhase
public import CatLib.Modular.WZW.TypeFInduction
public import CatLib.Modular.WZW.CharacterOrbit

/-! # Heights and levels of the positive short roots in F₄

Six of the positive short roots increase the level and have distinct
twists. The other six preserve the level. No positive short-root step
has the same twist as the diagonal.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem eps_level (i : Fin 12) : F₄.signedLevel (eps i) =
    ![1,1,1,1,0,1,0,1,0,0,0,0] i := by
  simp only [signedLevel,rank,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  revert i
  decide +kernel

theorem step_level_le (j : Bool × Fin 12) : F₄.signedLevel (step j) ≤ 1 := by
  rcases j with ⟨_ | _,j⟩ <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,map_neg] <;> revert j <;> decide +kernel

theorem eps_level_one_iff (j : Fin 12) :
    F₄.signedLevel (eps j) = 1 ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 7 := by
  rw [eps_level]
  revert j
  decide +kernel

theorem position_bounds (k : ℕ) (a : Weight .F₄ k) (j : Fin 12) :
    0 < position a.val j ∧ position a.val j + 1 < 2*F₄.shiftedLevel k := by
  have h := a.property
  rw [level_eq] at h
  rw [shiftedLevel, dualCoxeter_F₄]
  fin_cases j <;> simp [position,simpleCoeff] <;> omega

theorem letter_ne_one (k : ℕ) (a : Weight .F₄ k) (j : Fin 12) : letter k a.val j ≠ 1 := by
  rw [letter_eq]
  obtain ⟨hp,hl⟩ := position_bounds k a j
  exact (v_primitive k).pow_ne_one_of_pos_of_lt hp.ne' (by omega)

theorem twist_ne_one (k : ℕ) (a : Weight .F₄ k) (j : Fin 12) :
    v k * letter k a.val j ≠ 1 := by
  rw [letter_eq, ← pow_succ']
  exact (v_primitive k).pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero _) (position_bounds k a j).2

end CatLib.WZW.TypeF

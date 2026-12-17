/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:16:08 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFParents
public import CatLib.Modular.WZW.TypeFOrder

/-! # Two adjacent rows of the F₄ short-root graph

The parents (r+1,0,0,1) and (r,1,0,0) have the same level. Their
steps at indices 1 and 3, respectively, end at the same label. The
second row has only two upward candidates and at most one downward
step preserving the level. This permits treating it first.
-/

@[expose] public section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {k l : ℕ}

def special (a : Weight .F₄ k) : Prop := a.val 2 = 0 ∧ a.val 3 = 0 ∧ a.val 1 = 1

def critical (a : Weight .F₄ k) : Prop := a.val 3 = 1 ∧ a.val 2 = 0 ∧ a.val 1 = 0

theorem special_up (a : Weight .F₄ k) (ha : special a) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val + 1) :
    i = 0 ∨ i = 3 := by
  have e (j : Fin 4) : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
  have e₂ := e 2
  have e₃ := e 3
  rw [eps_table] at e₂ e₃
  unfold special at ha
  rcases (eps_level_one_iff i).mp (level_rise a x i h hp) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at e₂ e₃ ⊢ <;> omega

theorem special_down (a : Weight .F₄ k) (ha : special a) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + -eps i) (hp : F₄.level x.val = F₄.level a.val) :
    i = 9 := by
  have g : a.degree = x.degree + eps i := by rw [h,neg_add_cancel_right]
  have e (j : Fin 4) : (a.val j : ℤ) = (x.val j : ℤ) + eps i j := congrFun g j
  have e₂ := e 2
  have e₃ := e 3
  rw [eps_table] at e₂ e₃
  unfold special at ha
  rcases level_horizontal x a i g hp.symm with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at e₂ e₃ ⊢ <;> omega

theorem special_bound (a : Weight .F₄ k) (ha : special a) :
    position a.val 0 < 2*F₄.shiftedLevel k + 1 - position a.val 9 := by
  have hl := a.property
  rw [level_eq] at hl
  unfold special at ha
  simp [position, simpleCoeff, shiftedLevel]
  omega

theorem critical_horizontal (a : Weight .F₄ k) (ha : critical a) (x : Weight .F₄ l)
    (i : Fin 12) (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val) :
    0 < a.val 0 ∧ (i = 4 ∨ i = 9) ∧ position a.val i < position a.val 7 := by
  have e (j : Fin 4) : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  rw [eps_table] at e₀ e₁ e₂
  unfold critical at ha
  rcases level_horizontal a x i h hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [position,simpleCoeff] at e₀ e₁ e₂ ⊢ <;> omega

theorem critical_parent (a : Weight .F₄ k) (ha : critical a) (hp : 0 < a.val 0) :
    ∃ b : Weight .F₄ k, special b ∧ F₄.level b.val = F₄.level a.val ∧
      a.degree + eps 1 = b.degree + eps 3 := by
  have hl := a.property
  rw [level_eq] at hl
  unfold critical at ha
  let b : Weight .F₄ k := ⟨![a.val 0-1,1,0,0],by rw [level_eq]; simp; omega⟩
  refine ⟨b,⟨rfl,rfl,rfl⟩,by rw [level_eq,level_eq]; simp [b]; omega,?_⟩
  rw [eps_table,eps_table]
  ext i
  change Fin 4 at i
  fin_cases i <;> simp [Weight.degree,b] <;> omega

end CatLib.WZW.TypeF

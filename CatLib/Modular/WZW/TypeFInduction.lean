/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:05:52 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFLetter

/-! # Generation of every F₄ alcove by short-root steps

The four fundamental weights have paths of lengths one, two, three and
two from the vacuum, with the level increasing by one at each step.
Removing the final letter of such a path from a positive coordinate
gives a predecessor still in the alcove.
-/

@[expose] public section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : ℕ}

theorem level_eq (a : Fin 4 → ℕ) :
    F₄.level a = 2 * a 0 + 3 * a 1 + 2 * a 2 + a 3 := by
  simp [level,comark,rank,Fin.sum_univ_succ,add_assoc]

theorem label_step (a : Weight .F₄ k) (h : 0 < F₄.level a.val) :
    ∃ (b : Weight .F₄ k) (j : Fin 12), a.degree = b.degree + step (true,j) ∧
      F₄.level b.val + 1 = F₄.level a.val := by
  have ha := a.property
  rw [level_eq] at ha h
  by_cases h₃ : 0 < a.val 3
  · let b : Weight .F₄ k := ⟨![a.val 0,a.val 1,a.val 2,a.val 3 - 1], by
      rw [level_eq]; simp; omega⟩
    refine ⟨b,0,?_,?_⟩
    · rw [show step (true,0) = ![0,0,0,1] by decide]
      ext i
      change Fin 4 at i
      fin_cases i <;> simp [b,Weight.degree]; omega
    · rw [level_eq,level_eq]; simp [b]; omega
  by_cases h₂ : 0 < a.val 2
  · let b : Weight .F₄ k := ⟨![a.val 0,a.val 1,a.val 2 - 1,a.val 3 + 1], by
      rw [level_eq]; simp; omega⟩
    refine ⟨b,1,?_,?_⟩
    · rw [show step (true,1) = ![0,0,1,-1] by decide]
      ext i
      change Fin 4 at i
      fin_cases i <;> simp [b,Weight.degree]; omega
    · rw [level_eq,level_eq]; simp [b]; omega
  by_cases h₁ : 0 < a.val 1
  · let b : Weight .F₄ k := ⟨![a.val 0,a.val 1 - 1,a.val 2 + 1,a.val 3], by
      rw [level_eq]; simp; omega⟩
    refine ⟨b,2,?_,?_⟩
    · rw [show step (true,2) = ![0,1,-1,0] by decide]
      ext i
      change Fin 4 at i
      fin_cases i <;> simp [b,Weight.degree]; omega
    · rw [level_eq,level_eq]; simp [b]; omega
  let b : Weight .F₄ k := ⟨![a.val 0 - 1,a.val 1,a.val 2,a.val 3 + 1], by
    rw [level_eq]; simp; omega⟩
  refine ⟨b,7,?_,?_⟩
  · rw [show step (true,7) = ![1,0,0,-1] by decide]
    ext i
    change Fin 4 at i
    fin_cases i <;> simp [b,Weight.degree]; omega
  · rw [level_eq,level_eq]; simp [b]; omega

theorem vector_induction {P : Weight .F₄ k → Prop}
    (add : ∀ (a b : Weight .F₄ k) (j : Bool × Fin 12), b.degree = a.degree + step j → P a → P b)
    (unit : P (Weight.vacuum .F₄ k)) (a : Weight .F₄ k) : P a := by
  suffices ∀ m, ∀ b : Weight .F₄ k, F₄.level b.val = m → P b from this _ a rfl
  intro m
  induction m with
  | zero =>
    intro b h
    have he : b = Weight.vacuum .F₄ k := by
      apply Subtype.ext
      ext i
      change b.val i = 0
      exact Nat.eq_zero_of_le_zero ((F₄.coord_le_level b.val i).trans h.le)
    exact he.symm ▸ unit
  | succ m ih =>
    intro b h
    obtain ⟨c,j,e,l⟩ := label_step b (by omega)
    exact add c b (true,j) e (ih c (by omega))

end CatLib.WZW.TypeF

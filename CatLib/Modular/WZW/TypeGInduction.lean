/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:00:07 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGLetter

/-! # Generation of the G₂ alcove by short-root steps

The short fundamental weight is a single step. The long fundamental
weight is the sum of the first two positive short roots, each of level
one. Removing a step leaves a dominant weight at the previous level.
-/

@[expose] public section
namespace CatLib.WZW.TypeG
open DynkinType
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ}

theorem level_eq (a : Fin 2 → ℕ) : G₂.level a = 2 * a 0 + a 1 := by
  simp [level,comark,rank,Fin.sum_univ_two]

theorem label_step (a : Weight .G₂ k) (h : 0 < G₂.level a.val) :
    ∃ (b : Weight .G₂ k) (j : Fin 3), a.degree = b.degree + step (true,j) ∧
      G₂.level b.val + 1 = G₂.level a.val := by
  have ha := a.property
  rw [level_eq] at ha h
  by_cases e : a.val 1 = 0
  · let b : Weight .G₂ k := ⟨![a.val 0 - 1,1],by rw [level_eq]; simp; omega⟩
    refine ⟨b,1,?_,?_⟩
    · ext i
      change Fin 2 at i
      fin_cases i <;> simp [b,Weight.degree,step,eps] <;> omega
    · rw [level_eq,level_eq]
      simp [b]
      omega
  let b : Weight .G₂ k := ⟨![a.val 0,a.val 1 - 1],by rw [level_eq]; simp; omega⟩
  refine ⟨b,0,?_,?_⟩
  · ext i
    change Fin 2 at i
    fin_cases i <;> simp [b,Weight.degree,step,eps]
    omega
  · rw [level_eq,level_eq]
    simp [b]
    omega

theorem vector_induction {P : Weight .G₂ k → Prop}
    (add : ∀ (a b : Weight .G₂ k) (j : Bool × Fin 3), b.degree = a.degree + step j → P a → P b)
    (unit : P (Weight.vacuum .G₂ k)) (a : Weight .G₂ k) : P a := by
  suffices ∀ m, ∀ b : Weight .G₂ k, G₂.level b.val = m → P b from this _ a rfl
  intro m
  induction m with
  | zero =>
    intro b h
    have he : b = Weight.vacuum .G₂ k := by
      rw [level_eq] at h
      apply Subtype.ext
      ext i
      change Fin 2 at i
      fin_cases i
      · change b.val 0 = 0; omega
      · change b.val 1 = 0; omega
    exact he.symm ▸ unit
  | succ m ih =>
    intro b h
    obtain ⟨c,j,e,l⟩ := label_step b (by omega)
    exact add c b (true,j) e (ih c (by omega))

end CatLib.WZW.TypeG

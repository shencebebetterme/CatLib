/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:16:49 +08:00
-/
import CatLib.Modular.WZW.TypeFFusion

/-! # The F₄ short-root vector fusion rule -/

open CatLib CatLib.WZW CatLib.WZW.TypeF DynkinType
open scoped Classical
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk

example : (V).HasAlcoveCharacter := vector_character hk

example : (vectorFiber hk 0).card = 2 := by rw [vector_count,ite_eq_left rfl]

example (a c : Weight .F₄ k) (hne : c ≠ a) :
    F₄.verlinde k (V) a c = if ∃ j, c.degree = a.degree + step j then 1 else 0 :=
  vector_verlinde hk a c hne

example : F₄.verlinde k (V) (V) (V) = 1 := by
  rw [vector_verlinde_self]
  simp [vector]

example (a : Weight .F₄ k) (h₂ : 0 < a.val 2) (h₃ : 0 < a.val 3) :
    F₄.verlinde k (V) a a = 2 := by
  rw [vector_verlinde_self]
  norm_num [h₂.ne',h₃.ne']

#print axioms vector_probe
#print axioms vector_count
#print axioms vector_character
#print axioms vector_verlinde_all

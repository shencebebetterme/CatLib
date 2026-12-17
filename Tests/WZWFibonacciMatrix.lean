/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:07:56 +08:00
-/
import CatLib.Models.WZW.FibonacciMatrix

/-! # The two exceptional rank-two models and their WZW transforms -/

open CategoryTheory CatLib CatLib.WZW
noncomputable section

open G2LevelOne in
example : DynkinType.G₂.verlinde 1 ω₂ ω₂ ω₂ = 1 := by
  rw [G2LevelOne.verlinde_finrank, multiplicity, ite_eq_left (by decide), Nat.cast_one]

open F4LevelOne in
example : DynkinType.F₄.verlinde 1 ω₄ ω₄ ω₄ = 1 := by
  rw [F4LevelOne.verlinde_finrank, multiplicity, ite_eq_left (by decide), Nat.cast_one]

example : G2LevelOne.ω₂.qdim = F4LevelOne.ω₄.qdim :=
  Complex.ofReal_injective
    (G2LevelOne.qdim_fundamental.trans F4LevelOne.qdim_fundamental.symm)

#print axioms G2LevelOne.hopfLink_normalizedS
#print axioms F4LevelOne.hopfLink_normalizedS
#print axioms G2LevelOne.verlinde_finrank
#print axioms F4LevelOne.verlinde_finrank

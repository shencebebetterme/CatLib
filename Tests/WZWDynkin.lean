/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:26:06 +08:00
-/
import CatLib.Modular.WZW.Dynkin

/-! # WZW weights with the full lattice and Mathlib's node order -/

open CatLib.WZW

example (k : ℕ) : Weight (.A 1) k ≃ Fin (k + 1) := Weight.equivA1 k
example (t : DynkinType) : Unique (Weight t 0) := inferInstance

-- Non-self-dual fundamental weights in type A and the two half-spins in type D.
example : Fintype.card (Weight (.A 2) 1) = 3 := by decide
example : Fintype.card (Weight (.A 2) 3) = 10 := by decide
example : Fintype.card (Weight (.B 3) 1) = 3 := by decide
example : Fintype.card (Weight (.C 3) 1) = 4 := by decide
example : Fintype.card (Weight (.D 4) 1) = 4 := by decide
example : Weight (.D 4) 1 := ⟨![0, 0, 1, 0], by decide⟩
example : Weight (.D 4) 1 := ⟨![0, 0, 0, 1], by decide⟩

example : Fintype.card (Weight .E₆ 1) = 3 := by decide
example : Fintype.card (Weight .E₇ 1) = 2 := by decide
example : Fintype.card (Weight .E₈ 1) = 1 := by decide
example : Fintype.card (Weight .E₈ 2) = 3 := by decide
example : Fintype.card (Weight .F₄ 1) = 2 := by decide
example : Fintype.card (Weight .G₂ 1) = 2 := by decide
example : Weight .G₂ 1 := ⟨![0, 1], by decide⟩

#print axioms Weight.mem_tuples
#print axioms Weight.equivA1
#print axioms DynkinType.level_le_iff_shifted

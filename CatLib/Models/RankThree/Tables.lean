/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.Tables
public import Mathlib.Tactic.DeriveFintype

/-! # The five rank-three based rings -/

@[expose] public section

namespace CatLib.RankThree

set_option backward.isDefEq.respectTransparency false in
/-- The rows of Table 1, in source order. -/
inductive Model
  | pointed | ising | repS3 | evenE6 | evenSU2Five
  deriving DecidableEq, Fintype

/-- Multiplication on the ordered simple basis of the chosen model. -/
def table : Model → FusionTable 3
  | .pointed => pointedTable
  | .ising => selfDualTable 1 0 0 0
  | .repS3 => selfDualTable 1 0 1 0
  | .evenE6 => selfDualTable 1 0 2 0
  | .evenSU2Five => selfDualTable 1 1 1 0

/-- Duality on the simple basis, with the tensor unit labeled zero. -/
def dual : Model → Fin 3 → Fin 3
  | .pointed => fun i => -i
  | _ => id

/-- Each of the five model tables satisfies the based-ring axioms. -/
theorem table_laws : ∀ a, (table a).Laws 0 (dual a) := by
  intro a
  cases a <;> decide

/-- The five rows remain distinct under arbitrary permutations of the simples. -/
theorem eq_of_isomorphic {a b : Model} (h : (table a).Isomorphic (table b)) : a = b := by
  have check : ∀ a b, (table a).normSq = (table b).normSq →
      ((∃ i j k, table a i j k = 2) ↔ (∃ i j k, table b i j k = 2)) → a = b := by decide
  apply check a b h.normSq_eq
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨e i, e j, e k, (he _ _ _).symm.trans h⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨e.symm i, e.symm j, e.symm k, by rw [he]; simpa using h⟩

end CatLib.RankThree

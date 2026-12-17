/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.Table.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # Rank-three pointed and self-dual fusion rules -/

@[expose] public section

namespace CatLib.RankThree

/-- The structure constants of K(k,l,m,n), in the paper's order. -/
def selfDualTable (k l m n : ℕ) : FusionTable 3 :=
  ![![![1,0,0], ![0,1,0], ![0,0,1]],
    ![![0,1,0], ![1,m,k], ![0,k,l]],
    ![![0,0,1], ![0,k,l], ![1,l,n]]]

/-- The pointed table, the group ring of the cyclic group of order three. -/
def pointedTable : FusionTable 3 := fun i j k => if i+j=k then 1 else 0

/-- For self-dual labels, K(k,l,m,n) is associative precisely for the
single Diophantine constraint (2.2). -/
theorem selfDualTable_laws (k l m n : ℕ) :
    (selfDualTable k l m n).Laws 0 id ↔ k^2 + l^2 = k*n + l*m + 1 := by
  constructor
  · rintro ⟨_, _, _, _, _, a⟩
    have h := a 1 1 2 2
    simp [selfDualTable, Fin.sum_univ_three] at h
    nlinarith only [h]
  · intro ha
    refine ⟨?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j o
      fin_cases i <;> fin_cases j <;> fin_cases o <;> rfl
    · intro i j a b
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [selfDualTable, Fin.sum_univ_three, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] <;>
        nlinarith only [ha]

theorem pointedTable_laws : pointedTable.Laws 0 (fun i => -i) := by decide

end CatLib.RankThree

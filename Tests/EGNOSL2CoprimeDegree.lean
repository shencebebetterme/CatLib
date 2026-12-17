/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:26:01 +08:00
-/
import CatLib.GroupTheory.SL2CoprimeDegree

/-! The SL₂ lower bound used in the simple group tests for EGNO 7.12.23. -/

open CatLib.SL2Section Matrix Subgroup
open scoped MatrixGroups

example {F S : Type*} [Field F] [Finite F] [Group S] [Finite S] (f : SL(2,F) →* S)
    (cent : f.ker ≤ center SL(2,F)) (hF : 4 ≤ Nat.card F) (J : Subgroup S)
    (sol : Group.IsSolvable J) (cop : (Nat.card F).Coprime J.index) :
    Nat.card F ≤ J.index :=
  solvable_degree_coprime f cent hF J sol cop

#print axioms CatLib.SL2Section.eq_top_of_lower
#print axioms CatLib.SL2Section.proper_stabilizer
#print axioms CatLib.SL2Section.solvable_degree_coprime

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:56:13 +08:00
-/
import CatLib.HopfAlgebra.Quantum.RankOnePair
import CatLib.Modular.WZW.AlcoveModule

open CatLib CatLib.WZW QuantumGroup.Lusztig

private abbrev label (k n : ℕ) (h : n ≤ k) : Weight (.A 1) k :=
  (Weight.equivA1 k).symm ⟨n, Nat.lt_succ_of_le h⟩

-- This includes the upper wall and uses no assumption on the next factorial.
example (k n : ℕ) (hn : n+1 ≤ k) :
    ∃ z, GradedHighest (fun _ => n)
      ((label k 1 (Nat.le_trans (Nat.succ_pos n) hn)).alcoveModule.tensor (label k (n+1) hn).alcoveModule) z :=
  GradedHighest.rankOne_pair (n := n)
    (label k 1 (Nat.le_trans (Nat.succ_pos n) hn)).alcoveVector_highest (label k (n+1) hn).alcoveVector_highest
    ((label k (n+1) hn).coord_factorial_ne_zero 0)

-- The tensor square at level one contains a vacuum vector.
example :
    let X := (label 1 1 le_rfl).alcoveModule
    ∃ z, GradedHighest (fun _ => 0) (X.tensor X) z :=
  GradedHighest.rankOne_pair (n := 0)
    (label 1 1 le_rfl).alcoveVector_highest (label 1 1 le_rfl).alcoveVector_highest
    ((label 1 1 le_rfl).coord_factorial_ne_zero 0)

#print axioms GradedHighest.rankOne_pair

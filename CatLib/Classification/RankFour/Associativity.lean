/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.RankFour.Presentations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # Associativity equations for the rank-four census

The integer formulation covers both ordinary tables and signed tables. These
equivalences justify the polynomial tests in the paper's bounded search.
-/

@[expose] public section

namespace CatLib.RankFour

/-- Equality of the coefficient of `l` in `(ij)k` and `i(jk)`. -/
def Associative (t : Fin 4 → Fin 4 → Fin 4 → ℤ) : Prop :=
  ∀ i j k l, ∑ a, t i j a * t a k l = ∑ a, t j k a * t i a l

/-- The six self-dual equations, in the order of the paper. -/
def SelfDualEquations (a b c d e f g h i j : ℤ) : Prop :=
  a*d-b^2+b*g+c*h-d^2-e^2+1 = 0 ∧
  a*e-b*c+b*h+c*i-d*e-e*f = 0 ∧
  b*e-c*d+d*h-e*g+e*i-f*h = 0 ∧
  a*f+b*i-c^2+c*j-e^2-f^2+1 = 0 ∧
  b*f-c*e+d*i-e*h+e*j-f*i = 0 ∧
  d*f-e^2+g*i-h^2+h*j-i^2+1 = 0

/-- The four equations for a table with a dual pair. -/
def DualPairEquations (a b c d e f : ℤ) : Prop :=
  a*c-b^2+2*b*e-c^2-d^2+1 = 0 ∧
  a*d-b^2+b*e+b*f-2*c*d = 0 ∧
  b*(c-d)+d*(e-f) = 0 ∧
  -c^2+d^2-e^2+f^2-1 = 0

local macro "expand_table" : tactic =>
  `(tactic| simp [selfDualTable, dualPairTable, Fin.sum_univ_four,
    Matrix.cons_val, Fin.reduceFinMk] at *)

set_option maxHeartbeats 0 in
theorem selfDual_associative_iff (a b c d e f g h i j : ℤ) :
    Associative (selfDualTable a b c d e f g h i j) ↔
      SelfDualEquations a b c d e f g h i j := by
  constructor
  · intro hA
    have h₁ := hA 1 1 2 2
    have h₂ := hA 1 1 2 3
    have h₃ := hA 1 2 2 3
    have h₄ := hA 1 1 3 3
    have h₅ := hA 1 2 3 3
    have h₆ := hA 2 2 3 3
    clear hA
    unfold SelfDualEquations
    expand_table
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ r s t u
    fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases u <;> expand_table <;> linarith

set_option maxHeartbeats 0 in
theorem dualPair_associative_iff (a b c d e f : ℤ) :
    Associative (dualPairTable a b c d e f) ↔ DualPairEquations a b c d e f := by
  constructor
  · intro hA
    have h₁ := hA 1 1 2 2
    have h₂ := hA 1 1 2 3
    have h₃ := hA 1 2 2 2
    have h₄ := hA 2 2 3 2
    clear hA
    unfold DualPairEquations
    expand_table
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩ r s t u
    fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases u <;> expand_table <;> linarith

end CatLib.RankFour

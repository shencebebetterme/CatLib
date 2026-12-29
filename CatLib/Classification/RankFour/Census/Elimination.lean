/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Domains
import Mathlib.Tactic.LinearCombination

/-! # Integral elimination for a rank-four fusion matrix

Dong–Palcoux–Plessis, *Grothendieck rings of complex fusion categories:
rank 4*, §§10–11. We number a nonunit of smallest Perron dimension first.
For each first fusion matrix, the six associativity equations determine
the remaining entries by successive integral linear equations.
-/

@[expose] public section
namespace CatLib.RankFour.Census

/-- Relabel the three nonunit basis elements, in the six orders
`123, 132, 213, 231, 312, 321`. -/
def relabelings (p : Parameters) : List Parameters :=
  [p,
   ⟨p.a,p.c,p.b,p.f,p.e,p.d,p.j,p.i,p.h,p.g⟩,
   ⟨p.g,p.d,p.h,p.b,p.e,p.i,p.a,p.c,p.f,p.j⟩,
   ⟨p.g,p.h,p.d,p.i,p.e,p.b,p.j,p.f,p.c,p.a⟩,
   ⟨p.j,p.f,p.i,p.c,p.e,p.h,p.a,p.b,p.d,p.g⟩,
   ⟨p.j,p.i,p.f,p.h,p.e,p.c,p.g,p.d,p.b,p.a⟩]

/-- Remove the nontrivial invertibles and the rank-two subrings
`X² = 1 + m X` for `m ≥ 2`. The remaining isolated square has `m = 1`. -/
def admissibleSquares (p : Parameters) : Bool :=
  decide ((p.b = 0 ∧ p.c = 0 → p.a = 1) ∧ (p.d = 0 ∧ p.h = 0 → p.g = 1) ∧
    (p.f = 0 ∧ p.i = 0 → p.j = 1))

/-- Find the solutions of p·x+s=q·x+r below 60, using only
natural numbers. The equal-slope case retains the full interval. -/
def solutions (p q r s : ℕ) : List ℕ :=
  if p = q then if r = s then List.range 60 else [] else
    let x := (r-s+(s-r)) / (p-q+(q-p))
    if p*x+s = q*x+r ∧ x<60 then [x] else []

/-- Solve for the four remaining entries by two eliminations. -/
def completions (a b c d e f : ℕ) : List Parameters := do
  let H := b*c+e*(d+f)
  let M := b^2+d^2+e^2
  let hs := if b=0 then solutions c 0 M (1+a*d) else
    solutions (b*c*d+e*c^2) (b*c*f+e*b^2)
      (c*e*M+b*e*a*e+b*c*c*d) (c*e*(1+a*d)+b*e*H+b*c*b*e)
  let h ← hs
  let i ← solutions c 0 H (e*a+b*h)
  let gs := if b=0 then solutions e 0 (b*e+d*h+e*i) (c*d+f*h)
    else solutions b 0 M (1+a*d+c*h)
  let g ← gs
  let js := if c=0 then solutions e 0 (c*e+f*i+e*h) (b*f+d*i)
    else solutions c 0 (c^2+e^2+f^2) (1+a*f+b*i)
  let j ← js
  return ⟨a,b,c,d,e,f,g,h,i,j⟩


theorem mem_solutions {p q r s x : ℕ} (b : x < 60) (e : p*x+s = q*x+r) :
    x ∈ solutions p q r s := by
  by_cases h : p = q
  · subst q
    have u : s = r := Nat.add_left_cancel e
    simp [solutions,u,b]
  have n : 0 < p-q+(q-p) := by omega
  have u : r-s+(s-r) = x*(p-q+(q-p)) := by
    rw [mul_add, Nat.mul_sub, Nat.mul_sub, mul_comm x p, mul_comm x q]
    omega
  unfold solutions
  rw [ite_eq_right h,u,Nat.mul_div_cancel _ n]
  simp [e,b]

set_option maxHeartbeats 640000 in
/-- Every associative integral completion appears in the bounded list. -/
theorem mem_completions {a b c d e f g h i j : ℕ}
    (G : g < 60) (H : h < 60) (I : i < 60) (J : j < 60)
    (eqs : (Parameters.mk a b c d e f g h i j).equations) :
    (Parameters.mk a b c d e f g h i j) ∈ completions a b c d e f := by
  change SelfDualEquations a b c d e f g h i j at eqs
  obtain ⟨one,two,three,four,five,_⟩ := eqs
  simp only [completions,List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨h,?_,i,?_,g,?_,j,?_,List.mem_singleton_self _⟩
  · split <;> apply mem_solutions H <;> apply (Nat.cast_injective (R := ℤ)) <;> push_cast
    · subst b
      linear_combination one
    · linear_combination b*c*three + c*e*one - b*e*two
  · apply mem_solutions I
    apply Nat.cast_injective (R := ℤ)
    push_cast
    linear_combination two
  · split <;> apply mem_solutions G <;> apply Nat.cast_injective (R := ℤ) <;> push_cast
    · linear_combination -three
    · linear_combination one
  · split <;> apply mem_solutions J <;> apply Nat.cast_injective (R := ℤ) <;> push_cast
    · linear_combination five
    · linear_combination four

end CatLib.RankFour.Census

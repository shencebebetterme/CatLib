/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Data

/-! # Exhaustive self-dual rank-four tensor search

Equations (11.1), (11.2), and (11.4) are linear in the successive unknowns
`g`, `i`, and `j`. Solving them first leaves seven independent loops.
-/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

/-- Keep all legal solutions when the pivot vanishes. For a nonzero pivot
there is at most one solution, obtained by exact integer division. -/
def solveLinear (domain : List ℤ) (u r : ℤ) : List ℤ :=
  if u = 0 then
    if r = 0 then domain else []
  else
    let q := r / u
    if u*q = r ∧ q ∈ domain then [q] else []

/-- Eliminating `g` and `i` from (11.3) gives one more linear equation,
valid even when either earlier pivot vanishes. -/
def rowSolutions (D : Domains) (a b c d e f : ℤ) : List Parameters := do
  let pivot := b*c*(d-f) + e*(c^2-b^2)
  let rhs := c*e*(b^2+d^2+e^2-1-a*d) - b*e*(b*c+e*(d+f-a)) - b*c*(b*e-c*d)
  let h ← solveLinear D.h pivot rhs
  let g ← solveLinear D.g b (b^2 + d^2 + e^2 - 1 - a*d - c*h)
  let i ← solveLinear D.i c (b*c + e*(d+f-a) - b*h)
  let j ← solveLinear D.j c (c^2 + e^2 + f^2 - 1 - a*f - b*i)
  let p : Parameters := ⟨a,b,c,d,e,f,g,h,i,j⟩
  if p.equations then return p else failure

/-- Enumerate the associative tensors admitted by the ten coefficient domains. -/
def search (D : Domains) : List Parameters := do
  let b ← D.b
  let c ← D.c
  let d ← D.d
  let e ← D.e
  let f ← D.f
  let a ← D.a
  rowSolutions D a b c d e f

end Papers.Rank4

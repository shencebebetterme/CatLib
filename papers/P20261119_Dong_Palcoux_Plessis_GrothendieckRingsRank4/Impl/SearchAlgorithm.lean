/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Data

/-! # Exhaustive self-dual rank-four tensor search

Equations (11.1)–(11.6) determine the four remaining coefficients by
successive linear equations. At a singular pivot we switch to another
equation before falling back to enumeration.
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

/-- Eliminate `g,i` from (11.3) when both pivots are nonzero. Otherwise
(11.1) or (11.2) gives a simpler constraint on `h`. -/
def rowSolutions (D : Domains) (a b c d e f : ℤ) : List Parameters := do
  let A := b^2 + d^2 + e^2 - 1 - a*d
  let B := b*c + e*(d+f-a)
  let C := c^2 + e^2 + f^2 - 1 - a*f
  let hs := if b = 0 then solveLinear D.h c A
    else if c = 0 then solveLinear D.h b B
    else solveLinear D.h (b*c*(d-f) + e*(c^2-b^2)) (c*e*A - b*e*B - b*c*(b*e-c*d))
  let h ← hs
  let ivals := if c ≠ 0 then solveLinear D.i c (B - b*h)
    else if b = 0 ∧ C = 0 then solveLinear D.i 0 B
    else solveLinear D.i b C
  let i ← ivals
  let gs := if b ≠ 0 then solveLinear D.g b (A - c*h)
    else if h = 0 ∧ e = 0 then solveLinear D.g i (i^2 - d*f - 1)
    else solveLinear D.g e (b*e - c*d + (d-f)*h + e*i)
  let g ← gs
  let js := if c ≠ 0 then solveLinear D.j c (C - b*i)
    else if e ≠ 0 ∨ h = 0 then solveLinear D.j e (c*e - b*f + (f-d)*i + e*h)
    else solveLinear D.j h (e^2 - d*f - g*i + h^2 + i^2 - 1)
  let j ← js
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

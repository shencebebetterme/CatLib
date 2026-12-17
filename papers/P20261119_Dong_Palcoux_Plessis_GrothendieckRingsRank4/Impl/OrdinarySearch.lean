/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchCorrectness
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Casimir

/-! # The ordinary self-dual census of §§11–12 -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

/-- Relabel the three nonunit basis elements, in the six orders
`123, 132, 213, 231, 312, 321`. -/
def relabelings (p : Parameters) : List Parameters :=
  [p,
   ⟨p.a,p.c,p.b,p.f,p.e,p.d,p.j,p.i,p.h,p.g⟩,
   ⟨p.g,p.d,p.h,p.b,p.e,p.i,p.a,p.c,p.f,p.j⟩,
   ⟨p.g,p.h,p.d,p.i,p.e,p.b,p.j,p.f,p.c,p.a⟩,
   ⟨p.j,p.f,p.i,p.c,p.e,p.h,p.a,p.b,p.d,p.g⟩,
   ⟨p.j,p.i,p.f,p.h,p.e,p.c,p.g,p.d,p.b,p.a⟩]

/-- The paper minimizes the repeated-index entry `b` first, then uses the
original tuple order to break ties. -/
def labelKey (p : Parameters) : List ℤ :=
  [p.b,p.a,p.c,p.d,p.e,p.f,p.g,p.h,p.i,p.j]

def canonical (p : Parameters) : Bool :=
  (relabelings p).all fun q => decide (labelKey p ≤ labelKey q)

/-- Sylvester's four strict inequalities for `limit • I − B`. -/
def belowCutoff (p : Parameters) (limit : ℤ) : Bool :=
  let B := p.casimir
  let A : Matrix (Fin 4) (Fin 4) ℤ := fun i j => (if i = j then limit else 0) - B i j
  decide (0 < A 0 0 ∧ 0 < minor2 A 0 1 0 1 ∧
    0 < minor3 A 0 1 2 0 1 2 ∧ 0 < det4 A)

def entryDomain (bound : ℕ) : List ℤ := (List.range (bound+1)).map Int.ofNat

def rowBudget (limit b c d e f : ℤ) : ℤ :=
  limit-3-2*b^2-2*c^2-d^2-2*e^2-f^2

/-- The row bound is strict before subtracting the unit terms in `B₁₁`. -/
def diagonalDomain (bound : ℕ) (budget : ℤ) : List ℤ :=
  if budget < 0 then [] else entryDomain (min bound budget.toNat.sqrt)

/-- One slice of the census, indexed by the minimum repeated-index entry.
The slice can be checked independently of the other 31. -/
def ordinarySlice (bound : ℕ) (limit b : ℤ) : List Parameters := do
  let s := entryDomain bound
  let upper := s.filter (fun x => decide (b ≤ x))
  let D := {ordinaryDomains bound with h := upper, i := upper}
  let c ← upper
  let d ← upper
  let e ← s
  let f ← upper
  let a ← diagonalDomain bound (rowBudget limit b c d e f)
  let p ← rowSolutions D a b c d e f
  if canonical p && belowCutoff p limit then return p else failure

def ordinaryCensus (bound : ℕ) (limit : ℤ) : List Parameters :=
  (entryDomain bound).flatMap (ordinarySlice bound limit)

/-- Remove the nontrivial invertibles and the rank-two subrings
`X² = 1 + m X` for `m ≥ 2`. The remaining isolated square has `m = 1`. -/
def admissibleSquares (p : Parameters) : Bool :=
  decide ((p.b = 0 ∧ p.c = 0 → p.a = 1) ∧ (p.d = 0 ∧ p.h = 0 → p.g = 1) ∧
    (p.f = 0 ∧ p.i = 0 → p.j = 1))

end Papers.Rank4

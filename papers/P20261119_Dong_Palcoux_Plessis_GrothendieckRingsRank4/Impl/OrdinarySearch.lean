/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Elimination
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalLinearSearch
public import CatLib.Classification.RankFour.Census.Gram
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Casimir

/-! # The ordinary self-dual census of §§11–12 -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

export CatLib.RankFour.Census (relabelings admissibleSquares)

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

export CatLib.RankFour.Census (gramEntries gramEntries_eq)

def belowCutoffEntries (p : Parameters) (limit : ℤ) : Bool :=
  let B := gramEntries p
  let A : Matrix (Fin 4) (Fin 4) ℤ := fun i j => (if i = j then limit else 0) - B i j
  decide (0 < A 0 0 ∧ 0 < minor2 A 0 1 0 1 ∧
    0 < minor3 A 0 1 2 0 1 2 ∧ 0 < det4 A)

theorem belowCutoffEntries_eq (p : Parameters) (limit : ℤ) :
    belowCutoffEntries p limit = belowCutoff p limit := by
  simp only [belowCutoffEntries,belowCutoff,gramEntries_eq]

/-- Three cheap interval constraints from associativity before the diagonal
coefficient is chosen. -/
def rowFeasible (m b c d e f : ℤ) : Bool :=
  let h := e*(d+f)+b*c
  let g := b^2+d^2+e^2-1
  let j := c^2+e^2+f^2-1
  decide (b*(b+c)≤h ∧ h≤m*(e+b+c) ∧ b*c≤g ∧ g≤m*(d+b+c) ∧ b*b≤j ∧ j≤m*(f+b+c))

def boundedRows (pivotal : Bool) (m : ℕ) (limit b c d e f : ℤ) : List Parameters := do
  let budget := rowBudget limit b c d e f
  if budget<0 || !(rowFeasible m b c d e f) then failure else
  let top : ℤ := min m budget.toNat.sqrt
  let fixed := pivotal = true ∧ b=0 ∧ c=0
  let lo : ℤ := if fixed then 1 else 0
  let hi := if fixed then min 1 top else top
  let pivot := b*c*(d-f)+e*(c^2-b^2)
  let base := c*e*(b^2+d^2+e^2-1)-b*e*(b*c+e*(d+f))-b*c*(b*e-c*d)
  let slope := b*e^2-c*e*d
  let line := if b=0 then lineSolutions c (-d) (d^2+e^2-1) b m lo hi
    else lineSolutions pivot slope base b m lo hi
  let (h,a) ← line
  let i ← solveInterval b m c (b*c+e*(d+f-a)-b*h)
  let gs := if b=0 then solveInterval 0 m e (b*e-c*d+(d-f)*h+e*i)
    else solveInterval 0 m b (b^2+d^2+e^2-1-a*d-c*h)
  let g ← gs
  let js := if c ≠ 0 then solveInterval 0 m c (c^2+e^2+f^2-1-a*f-b*i)
    else if e ≠ 0 ∨ h = 0 then solveInterval 0 m e (c*e-b*f+(f-d)*i+e*h)
    else solveInterval 0 m h (e^2-d*f-g*i+h^2+i^2-1)
  let j ← js
  let p : Parameters := ⟨a,b,c,d,e,f,g,h,i,j⟩
  if p.equations ∧ canonical p=true ∧ (pivotal = true → admissibleSquares p=true) ∧ belowCutoffEntries p limit=true then return p else failure

/-- The remaining first-row square budget bounds each coordinate before
the next loop is entered. Reserving the minimum b² for each remaining
mixed coefficient avoids visiting any box outside the diagonal cutoff. -/
def squareRange (lo : ℤ) (m : ℕ) (budget : ℤ) : List ℤ :=
  intRange lo (min m (budget.toNat.sqrt:ℤ))

/-- In each slice b is the least repeated-index mixed coefficient. -/
def boundedSlice (pivotal : Bool) (m : ℕ) (limit b : ℤ) : List Parameters := do
  let available := limit-3-2*b^2
  let c ← squareRange b m ((available-2*b^2)/2)
  let afterC := available-2*c^2
  let d ← squareRange b m (afterC-b^2)
  let afterD := afterC-d^2
  let e ← squareRange 0 m ((afterD-b^2)/2)
  let f ← squareRange b m (afterD-2*e^2)
  boundedRows pivotal m limit b c d e f

/-- The ordinary census does not impose the rank-two subring test. -/
def ordinarySlice (bound : ℕ) (limit b : ℤ) : List Parameters :=
  boundedSlice false bound limit b

def ordinaryCensus (bound : ℕ) (limit : ℤ) : List Parameters :=
  (entryDomain bound).flatMap (ordinarySlice bound limit)

end Papers.Rank4

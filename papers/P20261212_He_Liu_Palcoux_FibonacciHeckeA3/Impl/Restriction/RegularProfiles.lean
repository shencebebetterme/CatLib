/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.PivotSearch

/-! # Restriction spectra and numerical obstructions for Theorem 3.1

For a Fibonacci matching, the norm signs of matched dimensions are
opposite. For two distinct generators, a set of levels larger than
its translate by five or more forces at least five common diagonal
ones. The indicator and trace computations then exclude that case.
This certificate uses the actual four-pivot search. No factorization
or list of candidate spectra is supplied to the theorem.
-/

@[expose] public section
namespace CatLib.MoritaClassification.FourPivot
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

abbrev Weight := ℕ × ℕ

def increase (v : Weight) : Weight := (v.2,v.1+v.2)

def plus (v : Weight) : Bool := v.1^2 + v.1*v.2 > v.2^2
def minus (v : Weight) : Bool := v.1^2 + v.1*v.2 < v.2^2

def special : Column := ⟨1,0,0,0⟩

def chosen : Fin 3 → Weight × Weight :=
  ![((2,3),(4,6)), ((3,5),(2,4)), ((3,5),(4,6))]

def low (n : Fin 3) (v : Weight) : Bool := v == (chosen n).1 || v == (chosen n).2

def high (n : Fin 3) (v : Weight) : Bool :=
  v == increase (chosen n).1 || v == increase (chosen n).2

def labels (L : List Column) : List Weight := (1,0) :: L.map (·.dim .regular)

def tally {α : Type*} (L : List α) (P : α → Bool) := (L.map (fun v => if P v then 1 else 0)).sum

/-- The regular case in the order of the search. -/
def hecke : List Column :=
  [⟨1,0,3,1⟩,⟨1,0,1,0⟩,⟨1,0,0,0⟩,
   ⟨0,1,1,3⟩,⟨0,1,0,2⟩,⟨0,1,0,2⟩,⟨0,1,0,1⟩,⟨0,1,0,1⟩,⟨0,1,0,1⟩,
   ⟨0,0,2,1⟩,⟨0,0,2,1⟩,⟨0,0,1,1⟩,⟨0,0,1,1⟩,⟨0,0,1,1⟩,⟨0,0,1,1⟩,
   ⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,
   ⟨0,0,0,1⟩,⟨0,0,0,1⟩,⟨0,0,0,1⟩,⟨0,0,0,1⟩]

def exceptionalSet : List Weight := [(0,2),(1,2),(2,3),(3,5),(4,6)]

private def check (L : List Column) : Bool :=
  let D := labels L
  L == hecke ||
  (D.contains (0,2) && L.all fun v => exceptionalSet.contains (v.dim .regular)) ||
  (0 < tally D (· == (0,1)) && tally D plus != tally D minus) ||
  (tally L (· == special) + 1 < tally D (· == (0,1)) &&
    decide (∃ n : Fin 3, tally D (high n) + 5 ≤ tally D (low n)))

private theorem cert : (profiles .regular).all check = true := by decide +kernel

theorem alternatives (L : List Column) (mem : L ∈ profiles .regular) :
    L = hecke ∨
    ((0,2) ∈ labels L ∧ ∀ v ∈ L, v.dim .regular ∈ exceptionalSet) ∨
    (0 < tally (labels L) (· == (0,1)) ∧ tally (labels L) plus ≠ tally (labels L) minus) ∨
    (tally L (· == special) + 1 < tally (labels L) (· == (0,1)) ∧
     ∃ n : Fin 3, tally (labels L) (high n) + 5 ≤ tally (labels L) (low n)) := by
  have q := List.all_eq_true.mp cert L mem
  simpa [check, or_assoc] using q

end CatLib.MoritaClassification.FourPivot

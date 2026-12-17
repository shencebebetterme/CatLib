/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:12:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Presentation

/-! # Alternating words on two Dynkin nodes

For an edge of a finite Cartan matrix the product of opposite entries
is zero, one, two or three. The rank-two longest element has an expression
ending in either of the two nodes. Removing the final node leaves the word
transporting its simple root to the simple root opposite to it.
-/

@[expose] public section
namespace CatLib.QuantumGroup.Datum
variable {k ι : Type*} [Field k] (D : Datum k ι) (i j : ι)

/-- Alternating word ending with `j`, before the final `i` in the braid. -/
def shortWord : List ι :=
  match (D.A i j * D.A j i).toNat with
  | 0 => [j]
  | 1 => [i,j]
  | 2 => [j,i,j]
  | _ => [j,i,j,i,j]

/-- Rank-two opposition exchanges the nodes exactly in the single-edge case. -/
def edgeOpposite : ι := if D.A i j * D.A j i = 1 then j else i

/-- Rank-two braid word ending in `i`. -/
def braidWord : List ι := D.shortWord i j ++ [i]

theorem braidWord_swap :
    D.braidWord j i = D.edgeOpposite i j :: D.shortWord i j := by
  simp only [braidWord, shortWord, edgeOpposite, mul_comm (D.A j i) (D.A i j)]
  generalize D.A i j * D.A j i = z
  cases z with
  | negSucc n => rfl
  | ofNat n =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n+3 => rfl

theorem shortWord_ne_nil : D.shortWord i j ≠ [] := by
  unfold shortWord
  split <;> simp

end CatLib.QuantumGroup.Datum

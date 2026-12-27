/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/Count.
-/
module

public import CatLib.Combinatorics.NoncrossingMatching
public import CatLib.TemperleyLieb.Diagram

@[expose] public section

/-!
# The number of Temperley–Lieb diagrams

The boundary points of a strip with `m` bottom and `n` top points, read counterclockwise, form a
line of `m + n` points, and a Temperley–Lieb diagram is a non-crossing perfect matching of that
line.  Hence there are `catalan ((m + n) / 2)` diagrams when `m + n` is even and none when it is
odd; in particular there are `catalan n` diagrams on `n` strands.

## Main results

* `CatLib.TemperleyLieb.card_diagram`, `CatLib.TemperleyLieb.card_diagram_self`: the count.
-/

namespace CatLib.TemperleyLieb

/-- The number of Temperley–Lieb diagrams with `m` bottom and `n` top points: the Catalan number
`catalan ((m + n) / 2)` when `m + n` is even, and zero when it is odd. -/
theorem card_diagram (m n : ℕ) :
    Fintype.card (Diagram m n) = if Even (m + n) then catalan ((m + n) / 2) else 0 := by
  have h := CatLib.NoncrossingMatching.natCard_of_numbering (W := Fin m ⊕ Fin n) boundaryPos
    boundaryPos_injective fun w => by simpa using boundaryPos_lt w
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, CatLib.NoncrossingMatching.count_eq] at h
  rw [← Nat.card_eq_fintype_card]
  exact h

/-- There are `catalan n` Temperley–Lieb diagrams on `n` strands. -/
theorem card_diagram_self (n : ℕ) : Fintype.card (Diagram n n) = catalan n := by
  rw [card_diagram, ite_eq_left ⟨n, rfl⟩, ← two_mul, Nat.mul_div_cancel_left n two_pos]

end CatLib.TemperleyLieb

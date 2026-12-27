/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:09:40 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungTableau
public import CatLib.YoungDiagram.Count

/-! # Standard numberings of Specht tableaux

An increasing numbering of a fixed partition gives the path in Young's lattice
obtained by adding its boxes in order. The path counts therefore apply to the
same tableaux used for the row and column stabilizers.
-/

@[expose] public section
noncomputable section

namespace CatLib.Specht.Tableau
open YoungDiagram
variable {n : ℕ} (p : Nat.Partition n)

/-- Row and column predecessors have smaller entries. -/
abbrev Standard := {T : Tableau p // IsStdSeq T.cell}

/-- Recover a numbering from the order of addition of the boxes. -/
def numbering (T : YoungDiagram.Std n) (h : T.shape = ofPartition p) : Tableau p :=
  Equiv.ofBijective
    (fun i => ⟨T.box i, by rw [← h, mem_cells, Std.mem_shape]; exact ⟨i, rfl⟩⟩)
    ⟨fun _ _ e => T.isStdSeq.1 (congrArg Subtype.val e), by
      rintro ⟨c, hc⟩
      rw [← h, mem_cells, Std.mem_shape] at hc
      obtain ⟨i, hi⟩ := hc
      exact ⟨i, Subtype.ext hi⟩⟩

/-- Standard Specht tableaux coincide with chains ending at the given shape. -/
def standardEquiv : Standard p ≃ {T : YoungDiagram.Std n // T.shape = ofPartition p} where
  toFun T := ⟨⟨T.1.cell, T.2⟩, YoungDiagram.ext T.1.cells⟩
  invFun T := ⟨numbering p T.1 T.2, T.1.isStdSeq⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => Subtype.ext rfl)
  right_inv _ := Subtype.ext (Std.ext fun _ => rfl)

@[simp] theorem standardEquiv_content (T : Standard p) (i : Fin n) :
    ((standardEquiv p T).1).content i = (T.1.col i : ℤ) - T.1.row i := rfl

theorem card_standard : Nat.card (Standard p) = numStandard (ofPartition p) :=
  (Nat.card_congr (standardEquiv p)).trans (Std.card_shape_eq_of_card (card_ofPartition p))

/-- Summing squares over partitions accounts for all permutations. -/
theorem sum_card_standard_sq (n : ℕ) :
    ∑ p : Nat.Partition n, Nat.card (Standard p) ^ 2 = n.factorial := by
  rw [← sum_numStandard_sq n]
  refine Finset.sum_bij (fun p _ => ofPartition p) (fun p _ => mem_ofCard.mpr (card_ofPartition p))
    ?_ ?_ (fun p _ => by rw [card_standard])
  · intro p _ q _ e
    exact equivPartition.symm.injective (Subtype.ext e)
  · intro μ hμ
    exact ⟨μ.toPartition (mem_ofCard.mp hμ), Finset.mem_univ _, ofPartition_toPartition _⟩

end CatLib.Specht.Tableau

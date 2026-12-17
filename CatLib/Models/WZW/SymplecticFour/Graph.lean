/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:10:26 +08:00
-/
module

public import CatLib.Modular.WZW.Dynkin
import Mathlib.Tactic

/-! # The vector graph of type C₃ at level four

The three Dynkin labels count columns of height one, two and three.
Complementation in the `3 × 4` rectangle reverses all four column
counts, including the empty columns.
-/

@[expose] public section
namespace CatLib.WZW.SymplecticFour

abbrev Label := Weight (.C 3) 4

/-- The full rectangle, with highest weight `4ω₃`. -/
def rectangle : Label := ⟨![0,0,4], by decide⟩

/-- The empty diagram. -/
abbrev empty : Label := Weight.vacuum (.C 3) 4

theorem level (a : Label) : a.val 0 + a.val 1 + a.val 2 ≤ 4 := by
  simpa [DynkinType.level, DynkinType.comark, DynkinType.rank, Fin.sum_univ_three] using a.property

/-- Rotate the complement of the diagram by a half turn. -/
def flip (a : Label) : Label :=
  ⟨![a.val 1, a.val 0, 4 - (a.val 0 + a.val 1 + a.val 2)], by
    simp [DynkinType.level, DynkinType.comark, DynkinType.rank, Fin.sum_univ_three]
    have := level a
    omega⟩

theorem flip_flip (a : Label) : flip (flip a) = a := by
  apply Subtype.ext
  funext j
  change Fin 3 at j
  have := level a
  fin_cases j <;> simp [flip]
  omega

theorem flip_empty : flip empty = rectangle := by decide

/-- Write the Dynkin labels as decimal digits to encode the six moves by
differences `±100`, `±90`, and `±9`. -/
def code (a : Label) : ℕ := 100 * a.val 0 + 10 * a.val 1 + a.val 2

/-- Adding or removing one box. -/
def Adj (a b : Label) : Prop := code b = code a + 100 ∨ code a = code b + 100 ∨
  code a = code b + 90 ∨ code b = code a + 90 ∨ code a = code b + 9 ∨ code b = code a + 9

instance (a b : Label) : Decidable (Adj a b) := by unfold Adj; infer_instance

theorem adj_symm (a b : Label) : Adj a b ↔ Adj b a := by unfold Adj; tauto

set_option maxHeartbeats 2500000 in
theorem adj_flip : ∀ a b : Label, Adj (flip a) (flip b) ↔ Adj a b := by decide +kernel

theorem rank : Fintype.card Label = 35 := by decide +kernel

end CatLib.WZW.SymplecticFour

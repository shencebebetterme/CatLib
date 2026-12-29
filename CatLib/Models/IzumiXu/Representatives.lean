/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:58:48 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.SparseSymbols

/-! # Reduced pentagon entries for the C₃ near-group fusion rules

With four noninvertible inputs, choose a group label or a character at
each of the three vertices on the source side. All three residues can
be made zero. The copy indices remain free. In multiplicity six this
leaves 3,219 equations on the four-noninvertible block.
-/

@[expose] public section
namespace CatLib.IzumiXu.Translation
open FusionMultiplicity.IntegerSymbols Coeff

abbrev Normal (x : Label) (i : ℕ) := x.val % 3 = 0 ∧ i % 3 = 0

abbrev reduced (s : Branch) [Add R] : Prop :=
  ∀ (x : Label) (i : Fin (rule s 3 3 x)), Normal x i →
    ∀ (p : Label) (j : Fin (rule s x 3 p)), Normal p j →
    ∀ (e : Label) (k : Fin (rule s p 3 e)), Normal e k →
    ∀ (z : Label) (l : Fin (rule s 3 3 z)) (t : Label) (m : Fin (rule s 3 z t))
      (n : Fin (rule s 3 t e)),
      (symbols s).leftNumerator 3 3 3 3 e x p z t i j k l m n =
        times s scale ((symbols s).rightNumerator 3 3 3 3 e x p z t i j k l m n)

set_option maxRecDepth 100000
set_option maxHeartbeats 35000000

theorem representatives (s : Branch) : reduced s := by
  suffices h : @reduced s sparseAdd by
    rw [sparseAdd_eq] at h
    exact h
  cases s
  · unfold reduced
    decide +kernel
  · unfold reduced
    intro x
    fin_cases x
    · as_aux_lemma => decide +kernel
    · decide +kernel
    · decide +kernel
    intro i
    fin_cases i <;> as_aux_lemma => decide +kernel

end CatLib.IzumiXu.Translation

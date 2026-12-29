/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:50:36 +08:00
-/
module

public import CatLib.Models.TwoDTwo.Inverses
public import Mathlib.Tactic.FinCases

/-! # The sixteen representative pentagons of 2D2

Each input is either the unit or ρ. The 3,408 matrix entries over all
output and multiplicity labels are checked exactly.
-/

@[expose] public section
namespace CatLib.TwoDTwo
open FusionMultiplicity

def standard (i : Fin 2) : Label := if i = 0 then 0 else 2

private theorem both {P : Fin 2 → Prop} (h₀ : P 0) (h₁ : P 1) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

private theorem four {P : Label → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

set_option maxRecDepth 100000 in
set_option maxHeartbeats 22000000 in
theorem representatives : ∀ (a b c d : Fin 2),
    symbols.PentagonAt (standard a) (standard b) (standard c) (standard d) := by
  iterate 4
    refine both ?_ ?_
    · as_aux_lemma => decide +kernel
  unfold IntegerSymbols.PentagonAt
  refine four ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => decide +kernel

end CatLib.TwoDTwo

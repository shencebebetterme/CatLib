/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:53 +08:00
-/
module

import CatLib.Classification.RankFive.CyclicQuartic.Exclusion

/-! # Checks of the cyclic quartic exclusion -/

open CatLib.RankFive.CyclicQuartic

example {f g r A : ℕ} {q α : Fin 4 → ℝ} (h : Data f g r A q α) : False :=
  h.impossible

/-- Representatives of the direct and translated tests, and the
nonexceptional quadratic bound at radicand five. -/
example :
    pairTest 5 9 4 45 = true ∧ pairTest 4 16 9 128 = true ∧
      pairTest 5 14 8 80 = false := by
  decide +kernel

#print axioms CatLib.RankFive.CyclicQuartic.computed
#print axioms CatLib.RankFive.CyclicQuartic.Data.impossible

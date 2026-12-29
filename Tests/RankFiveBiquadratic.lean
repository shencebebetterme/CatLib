/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:18:39 +08:00
-/
module

import CatLib.Classification.RankFive.Biquadratic.Exclusion

/-! # Tests for the biquadratic obstruction in rank five -/

open CatLib.RankFive.Biquadratic

example {f g r A : ℕ} {q α : Fin 4 → ℝ} (h : Data f g r A q α) : False :=
  h.impossible

example :
    residual 4 16 112 128 224 = true ∧ residual 4 24 272 288 544 = true ∧
      residual 4 24 352 384 528 = true := by
  decide +kernel

#print axioms CatLib.RankFive.Biquadratic.computed
#print axioms CatLib.RankFive.Biquadratic.Data.impossible

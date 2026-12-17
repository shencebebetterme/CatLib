/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:45:25 +08:00
-/
module

public import CatLib.Classification.RankFour.ComplementaryField

public import CatLib.NumberTheory.QuadraticEmbeddings

/-! # Arithmetic of two conjugate codegrees in a common quadratic field -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
export CatLib.QuadraticCharacter (quadratic_fixed_integer quadratic_norm_divides_trace_sq
  quadratic_discriminant_product five_dvd_conjugate_character_trace quadratic_pair_discriminant
  quadratic_quotient_trace_lower)

end CatLib.RankFour

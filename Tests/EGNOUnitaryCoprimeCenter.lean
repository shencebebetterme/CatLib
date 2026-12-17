/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:27:14 +08:00
-/
import CatLib.GroupTheory.UnitaryCoprimeCenter

/-! The special unitary center in the small ranks used for EGNO 7.12.23. -/

open CatLib.Unitary Matrix

variable {F : Type*} [Field F] [StarRing F] [Finite F]
    (card : Nat.card F = 2 ^ 2) (star_pow : ∀ x : F, star x = x ^ 2)

include card star_pow

example : Subgroup.center (specialUnitaryGroup (Fin 4) F) = ⊥ :=
  center_eq_bot_of_coprime (by decide) card star_pow (by decide) (by decide)

example : Subgroup.center (specialUnitaryGroup (Fin 5) F) = ⊥ :=
  center_eq_bot_of_coprime (by decide) card star_pow (by decide) (by decide)

#print axioms CatLib.Unitary.central_diagonal_eq
#print axioms CatLib.Unitary.central_scalar
#print axioms CatLib.Unitary.center_eq_bot_of_coprime

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:23:59 +08:00
-/
import CatLib.GroupTheory.UnitaryHyperbolic

open CatLib Matrix Subgroup
open scoped MatrixGroups

example {F : Type*} [Field F] [Finite F] [StarRing F] {Q : ℕ} (hq : 2 ≤ Q)
    (card : Nat.card F = Q ^ 2) (star_pow : ∀ x : F, star x = x ^ Q) :
    ∃ f : SL(2,F) →* (specialUnitaryGroup (Fin 5) F ⧸ center (specialUnitaryGroup (Fin 5) F)),
      f.ker ≤ center SL(2,F) :=
  CatLib.Unitary.exists_hyperbolic hq card star_pow (by decide) _ le_rfl

#check CatLib.Unitary.exists_hyperbolic
#print axioms CatLib.Unitary.exists_special
#print axioms CatLib.Unitary.exists_special_of_le
#print axioms CatLib.Unitary.hyperbolicForm_hermitian
#print axioms CatLib.Unitary.hyperbolicForm_unit
#print axioms CatLib.Unitary.hyperbolic_injective
#print axioms CatLib.Unitary.hyperbolic_det
#print axioms CatLib.Unitary.hyperbolic_preserves
#print axioms CatLib.Unitary.exists_hyperbolic_embedding
#print axioms CatLib.Unitary.exists_hyperbolic

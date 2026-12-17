/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:23:14 +08:00
-/
import CatLib.GroupTheory.UnitaryBasisMatrix

/-! The finite-field Hermitian basis input to the unitary group case of EGNO 7.12.23. -/

open CatLib.Unitary Matrix

variable {F : Type*} [Field F] [Finite F] [StarRing F]
    {Q : ℕ} (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2) (star_pow : ∀ x : F, star x = x ^ Q)

include hq card star_pow

example {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : V → V → F) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (smul : ∀ x y (a : F), B x (a • y) = a * B x y)
    (herm : ∀ x y, B y x = star (B x y)) (nd : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 :=
  exists_orthonormal_basis hq card star_pow B add smul herm nd rfl

example {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι F)
    (herm : B.IsHermitian) (unit : IsUnit B) :
    ∃ P : Matrix ι ι F, IsUnit P ∧ Pᴴ * P = B :=
  exists_gram hq card star_pow B herm unit

#print axioms CatLib.Unitary.exists_not_fixed
#print axioms CatLib.Unitary.exists_nontrivial_norm_one
#print axioms CatLib.Unitary.exists_norm_eq
#print axioms CatLib.Unitary.exists_unit_vector
#print axioms CatLib.Unitary.exists_complement
#print axioms CatLib.Unitary.exists_orthonormal_basis
#print axioms CatLib.Unitary.exists_gram

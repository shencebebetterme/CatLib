/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:43:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Roots
public import CatLib.HopfAlgebra.Quantum.GenericParameter
public import Mathlib.Basic.Complex.Basic

/-! # Rank one as a finite-type datum at generic parameter -/

@[expose] public section
namespace CatLib.SlTwo.Generic
open QuantumGroup QuantumGroup.CartanDatum

variable (D : Datum ℂ (Fin 1))

/-- The infinite-order condition used for the strings implies genericity
of the parameter in the Drinfeld–Jimbo presentation. -/
theorem not_isOfFinOrder (inf : orderOf ((D.param 0 : ℂ)^2) = 0) :
    ¬ IsOfFinOrder D.q := by
  rw [← Units.val_pow_eq_pow_val, orderOf_units, orderOf_eq_zero_iff] at inf
  exact fun h => inf h.pow.pow

/-- In rank one the form evaluates to twice the symmetrizer times a square. -/
theorem isFiniteType : D.IsFiniteType := by
  intro β hβ
  have hn : β 0 ≠ 0 := fun h => hβ (funext fun i => (Subsingleton.elim i 0) ▸ h)
  simp only [rootNorm, form, toWeight, Fin.sum_univ_one, Pi.smul_apply, simpleRoot, D.diag,
    smul_eq_mul]
  rw [mul_left_comm (D.d 0 : ℤ), ← mul_assoc]
  exact mul_pos (mul_self_pos.mpr hn) (mul_pos (Int.natCast_pos.mpr (D.pos 0)) (by decide))

end CatLib.SlTwo.Generic

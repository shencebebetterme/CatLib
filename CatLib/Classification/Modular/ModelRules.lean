/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionRing.Table.Relabel
public import CatLib.Models.SlTwo.EvenFusion
public import CatLib.Models.RankFive.Tables
public import Mathlib.Data.ZMod.Defs

@[expose] public section

/-! # Numbering the simple labels of the standard low-rank models -/

namespace ModularData

open CatLib

/-- Number the even weights 0, 2, …, 2m at odd level 2m+1 by half their value. -/
def evenLabels (m : ℕ) : Fin (m + 1) ≃ Fin ((2 * m + 1) / 2 + 1) :=
  finCongr (by omega)

/-- The fusion rule of the integer spins `0, …, m` of `SU(2)` at the odd level `2 m + 1`: `c`
occurs in the product of `a` and `b`, once, when the three spins satisfy the triangle
inequalities and `a + b + c ≤ 2 m + 1`. -/
abbrev psu2Rule (m : ℕ) : FusionTable (m + 1) :=
  FusionTable.reindex (SlTwo.evenTable (2 * m + 1)) (evenLabels m)

theorem psu2Rule_apply (m : ℕ) (a b c : Fin (m + 1)) :
    psu2Rule m a b c =
  if c.1 ≤ a.1 + b.1 ∧ a.1 ≤ b.1 + c.1 ∧ b.1 ≤ a.1 + c.1 ∧ a.1 + b.1 + c.1 ≤ 2 * m + 1
    then 1 else 0 := by
  change SlTwo.fusionCoeff (2 * m + 1) (2 * a.val) (2 * b.val) (2 * c.val) = _
  rw [SlTwo.fusionCoeff]
  apply if_congr _ rfl rfl
  simp only [Nat.even_iff]
  omega

/-- Order the native table by the unit, the adjoint, the conjugate pair and
the remaining self-dual label, as used in the Galois calculation. -/
def adjointLabels : Equiv.Perm (Fin 5) where
  toFun := ![0, 1, 3, 4, 2]
  invFun := ![0, 1, 4, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The fusion rule of the five simple objects of `SU(3)` at level `4` with weights in the root
lattice.  The labels `0, 1, 2, 3, 4` stand for the weights `(0, 0)`, `(1, 1)`, `(3, 0)`,
`(0, 3)`, `(2, 2)`; with `Y`, `X`, `X'`, `Z` for the last four the products are
`Y Y = 1 + 2 Y + X + X' + Z`, `Y X = Y + X + Z`, `Y X' = Y + X' + Z`, `Y Z = Y + X + X' + Z`,
`X X = X' + Z`, `X X' = 1 + Y`, `X Z = Y + X'`, `X' X' = X + Z`, `X' Z = Y + X` and
`Z Z = 1 + Y + Z`. -/
abbrev psu3FourRule : FusionTable 5 :=
  FusionTable.reindex (RankFive.table .adjointSU3Level4) adjointLabels

end ModularData

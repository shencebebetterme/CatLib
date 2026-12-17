/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:33:38 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Alcove
import Mathlib.Tactic.FinCases

/-! # Clebsch–Gordan channels at level two

In a channel a ⊗ b → c the indices i, j, l are the basis positions in
the respective highest-weight modules. We choose the normalizations
simultaneously for all five non-unit channels. This fixes the gauge of
the recoupling matrices, including the sign of the vacuum coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Weight QuantumSL2Generator Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Channels for the truncated tensor product. -/
def channel : Weight → Weight → Weight → Bool
  | vacuum, a, b => decide (a = b)
  | a, vacuum, b => decide (a = b)
  | spin, spin, vacuum | spin, spin, vector | vector, vector, vacuum => true
  | spin, vector, spin | vector, spin, spin => true
  | _, _, _ => false

variable {k : Type} [Field k] (q : k)

/-- Coefficients of the map from the simple module into the full tensor product. -/
def incEntry : Weight → Weight → Weight → ℕ → ℕ → ℕ → k
  | vacuum, a, b, _, j, l => if a = b ∧ j = l then 1 else 0
  | a, vacuum, b, i, _, l => if a = b ∧ i = l then 1 else 0
  | spin, spin, vacuum, 0, 1, 0 => -q
  | spin, spin, vacuum, 1, 0, 0 => 1
  | spin, spin, vector, 0, 0, 0 => 1
  | spin, spin, vector, 0, 1, 1 => -q^3
  | spin, spin, vector, 1, 0, 1 => 1
  | spin, spin, vector, 1, 1, 2 => 1
  | spin, vector, spin, 0, 1, 0 => q^2
  | spin, vector, spin, 1, 0, 0 => q^3-q
  | spin, vector, spin, 0, 2, 1 => q^2+1
  | spin, vector, spin, 1, 1, 1 => -1
  | vector, spin, spin, 0, 1, 0 => q^2+1
  | vector, spin, spin, 1, 0, 0 => -1
  | vector, spin, spin, 1, 1, 1 => q^2
  | vector, spin, spin, 2, 0, 1 => q^3-q
  | vector, vector, vacuum, 0, 2, 0 => -q^3-q
  | vector, vector, vacuum, 1, 1, 0 => q^2
  | vector, vector, vacuum, 2, 0, 0 => q^3-q
  | _, _, _, _, _, _ => 0

/-- Coefficients in the reverse direction, normalized to retract the inclusions. -/
def projEntry : Weight → Weight → Weight → ℕ → ℕ → ℕ → k
  | vacuum, a, b, _, j, l => if a = b ∧ j = l then 1 else 0
  | a, vacuum, b, i, _, l => if a = b ∧ i = l then 1 else 0
  | spin, spin, vacuum, 0, 1, 0 => (q^3-q)/2
  | spin, spin, vacuum, 1, 0, 0 => (1-q^2)/2
  | spin, spin, vector, 0, 0, 0 => 1
  | spin, spin, vector, 0, 1, 1 => (q-q^3)/2
  | spin, spin, vector, 1, 0, 1 => (q^2+1)/2
  | spin, spin, vector, 1, 1, 2 => 1
  | spin, vector, spin, 0, 1, 0 => 1
  | spin, vector, spin, 1, 0, 0 => q^3
  | spin, vector, spin, 0, 2, 1 => 1
  | spin, vector, spin, 1, 1, 1 => q^2
  | vector, spin, spin, 0, 1, 0 => 1
  | vector, spin, spin, 1, 0, 0 => q^2
  | vector, spin, spin, 1, 1, 1 => 1
  | vector, spin, spin, 2, 0, 1 => q^3
  | vector, vector, vacuum, 0, 2, 0 => (q^3-q)/2
  | vector, vector, vacuum, 1, 1, 0 => -q^2
  | vector, vector, vacuum, 2, 0, 0 => (q^3+q)/2
  | _, _, _, _, _, _ => 0

def inc (a b c : Weight) : Matrix (BasisIndex a × BasisIndex b) (BasisIndex c) k :=
  Matrix.of fun i j => incEntry q a b c i.1.val i.2.val j.val

def proj (a b c : Weight) : Matrix (BasisIndex c) (BasisIndex a × BasisIndex b) k :=
  Matrix.of fun i j => projEntry q a b c j.1.val j.2.val i.val

theorem inc_zero {a b c : Weight} (h : ¬channel a b c) : inc q a b c = 0 := by
  cases a <;> cases b <;> cases c <;> simp [channel] at h <;>
    ext i j <;> simp [inc,incEntry]

theorem proj_zero {a b c : Weight} (h : ¬channel a b c) : proj q a b c = 0 := by
  cases a <;> cases b <;> cases c <;> simp [channel] at h <;>
    ext i j <;> simp [proj,projEntry]

variable {q} [CharZero k] (hq : IsPrimitiveRoot q 8)

include hq in
theorem retract (a b c : Weight) (h : channel a b c) : proj q a b c * inc q a b c = 1 := by
  have hf := fourth hq
  cases a <;> cases b <;> cases c <;> simp [channel] at h <;>
    ext i j <;> simp only [BasisIndex, highest] at i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, BasisIndex, highest, Fin.sum_univ_succ,
      inc, proj, incEntry, projEntry] <;> grind

end CatLib.VerlindeTwo

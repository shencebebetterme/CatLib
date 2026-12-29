/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:29:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.MatrixPairing
public import CatLib.HopfAlgebra.Quantum.SL2.WeylPair
import Mathlib.Tactic.FinCases

/-! # The invariant form on the fundamental tilting module

The integral lower channel in the first tensor square supplies a cup.
The cap must be multiplied by −[2] for the snake identity. Thus the
closed unoriented loop equals −[2], even though the quantum trace of
the identity is [2].
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open CategoryTheory MonoidalCategory Matrix QuantumGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type} [Field k] {q : kˣ}
    (hq : (q : k) ≠ (q : k)⁻¹) (h : ∀ j : ℕ, 0 < j → j ≤ 2 → quantumInteger k q j ≠ 0)
local notation "Q" => quantumInteger k q
local notation "V" => Tilting.standard q

def cup : 𝟙_ (Tilting q) ⟶ (V) ⊗ (V) :=
  ⟨down q 0, by
    have v := down_divided q 0 hq h
    rw [moduleData_zero,moduleData_one q hq] at v
    exact v⟩

def cap : (V) ⊗ (V) ⟶ 𝟙_ (Tilting q) :=
  -(Q 2) • (⟨downProj q 0, by
    have v := downProj_divided q 0 hq h
    rw [moduleData_zero,moduleData_one q hq] at v
    exact v⟩ : (V) ⊗ (V) ⟶ 𝟙_ (Tilting q))

theorem pairing_inverse :
    Tilting.capMatrix (V) (cap hq h) * Tilting.cupMatrix (V) (cup hq h) = 1 := by
  change (Matrix.of (fun i j : Fin 2 => -(Q 2) * downProj q 0 0 (i,j))) *
    (Matrix.of (fun i j : Fin 2 => down q 0 (i,j) 0)) = 1
  have z : Q 2 ≠ 0 := by simpa using denominator q 0 h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, downProj, down, deg, bottomDual, bottom,
      remaining,integer_one q hq,weight, mul_div_cancel₀ _ z]

@[instance_reducible] def standardPairing : ExactPairing (V) (V) :=
  Tilting.selfPairing (V) (cup hq h) (cap hq h) (pairing_inverse hq h)

theorem standardPairing_loop :
    (standardPairing hq h).coevaluation' ≫ (standardPairing hq h).evaluation' =
      -(Q 2) • 𝟙 (𝟙_ (Tilting q)) := by
  apply Subtype.ext
  change (-(Q 2) • downProj q 0) * down q 0 = -(Q 2) • (1 : Matrix (Fin 1) _ k)
  rw [Matrix.smul_mul, (orthogonality q 0 (denominator q 0 h)).2.2.2]

end CatLib.QuantumSL2.Weyl

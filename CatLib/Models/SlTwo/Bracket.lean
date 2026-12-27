/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Models.SlTwo.SMatrix

/-! # Circle and twist eigenvalues in the bracket convention
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Bracket
variable {K : Type*} [Field K]

/-- Value of a contractible circle in the bracket convention. -/
def loop (a : K) := -a^2 - a⁻¹^2

/-- Encircling a pair of weight `j` has the circle value at `A^(j+1)`. -/
def loopEigen (A : Kˣ) (j : ℕ) : K := loop ((A : K) ^ (j+1))

theorem loopEigen_eq (A : Kˣ) (j : ℕ) :
    loopEigen A j = -((A : K) ^ (2 * j + 2) + ((A : K) ^ (2 * j + 2))⁻¹) := by
  rw [loopEigen,loop,inv_pow,← pow_mul,show (j+1)*2 = 2*j+2 by ring]
  ring

/-- Twist of a weight in the bracket normalization. -/
def twistValue (A : Kˣ) (j : ℕ) : K := (-1)^j * (A : K) ^ (j^2 + 2*j)

/-- At the positive fourth root parameter the sign distinguishes the
bracket normalization from the Casimir convention. -/
theorem twistValue_casimir (k : ℕ) (j : Weight k) :
    twistValue (Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * ((k : ℂ)+2))))
      (Complex.exp_ne_zero _)) j = (-1) ^ j.val * twist k j := by
  rw [twistValue,Units.val_mk0,← Complex.exp_nat_mul,twist_def]
  congr 2
  push_cast
  ring

end CatLib.SlTwo.Bracket

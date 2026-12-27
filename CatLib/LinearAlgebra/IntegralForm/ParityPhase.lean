/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.MatrixGaussSum
public import CatLib.NumberTheory.QuadraticCharacterSum

/-! # The quadratic phase modulo two

The phase at the fourth root of unity depends only on the residue
vector by the general change of representatives formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralForm

open Finset Matrix Complex
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The canonical integral lift of a vector modulo two. -/
def parityVec (v : n → ZMod 2) : n → ℤ := fun i => ((v i).val : ℤ)

/-- Componentwise reduction modulo two. -/
def parityRed (z : n → ℤ) : n → ZMod 2 := fun i => z i

omit [Fintype n] [DecidableEq n] in
theorem parityRed_parityVec (v : n → ZMod 2) : parityRed (parityVec v) = v := by
  ext i
  simp [parityRed, parityVec]

omit [Fintype n] [DecidableEq n] in
theorem exists_eq_parityVec_add (z : n → ℤ) :
    ∃ w, z = parityVec (parityRed z) + (2 : ℤ) • w := by
  have h (i : n) : (2 : ℤ) ∣ z i - parityVec (parityRed z) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simp [parityVec, parityRed]
  choose w hw using h
  exact ⟨w, funext fun i => (sub_eq_iff_eq_add'.mp (hw i))⟩

omit [Fintype n] [DecidableEq n] in
theorem parityRed_add_two_smul (z w : n → ℤ) : parityRed (z + (2 : ℤ) • w) = parityRed z := by
  ext i
  simp [parityRed, show (2 : ZMod 2) = 0 by decide]

omit [Fintype n] [DecidableEq n] in
theorem exists_parityVec_add (x y : n → ZMod 2) :
    ∃ w, parityVec x + parityVec y = parityVec (x + y) + (2 : ℤ) • w := by
  have h : parityRed (parityVec x + parityVec y) = x + y := by
    ext i
    simp [parityRed, parityVec]
  simpa only [h] using exists_eq_parityVec_add (parityVec x + parityVec y)

/-- `i` to the power `z A z`. -/
def parityWeight (A : Matrix n n ℤ) (z : n → ℤ) : ℂ := I ^ (z ⬝ᵥ A *ᵥ z)

omit [DecidableEq n] in
theorem parityWeight_eq_expPiI (A : Matrix n n ℤ) (z : n → ℤ) :
    parityWeight A z = expPiI (((z ⬝ᵥ A *ᵥ z : ℤ) : ℚ) / 2) := by
  have hI : I = cexp (Real.pi * I / 2) := by
    rw [show (Real.pi : ℂ) * I / 2 = (Real.pi / 2 : ℂ) * I by ring, Complex.exp_pi_div_two_mul_I]
  rw [parityWeight, expPiI_apply]
  conv_lhs => rw [hI, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

omit [DecidableEq n] in
theorem parityWeight_add_two_smul {A : Matrix n n ℤ} (hA : A.IsSymm) (z w : n → ℤ) :
    parityWeight A (z + (2 : ℤ) • w) = parityWeight A z := by
  exact zpow_dotProduct_mulVec_eq_of_intCast_eq (N := 2) I_pow_four I_pow_four hA
    (fun i => congrFun (parityRed_add_two_smul z w) i)

end CatLib.IntegralForm

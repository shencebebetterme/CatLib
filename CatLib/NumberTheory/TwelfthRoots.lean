/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:51:33 +08:00
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exponent coordinates for twelfth roots of unity -/

@[expose] public section
namespace CatLib.TwelfthRoot

noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((12 : ℕ) : ℂ))

theorem primitive : IsPrimitiveRoot ζ 12 :=
  Complex.isPrimitiveRoot_exp 12 (by decide)

noncomputable def phase (n : ℕ) := ζ ^ n

@[simp] theorem zero : phase 0 = 1 := pow_zero _
theorem add (a b : ℕ) : phase (a + b) = phase a * phase b := pow_add _ _ _
theorem period : phase 12 = 1 := primitive.pow_eq_one

@[simp] theorem third : phase 3 = Complex.I := by
  unfold phase ζ
  rw [← Complex.exp_nat_mul]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1
  push_cast
  ring

@[simp] theorem sixth : phase 6 = -1 := by
  rw [show 6 = 3 + 3 from rfl,add,third,Complex.I_mul_I]

theorem fourth : phase 4 = phase 2 - 1 := by
  have u : phase 4 ≠ 1 := fun e =>
    (show 4 ≠ 0 by decide) (primitive.pow_inj (by decide : 4 < 12) (by decide : 0 < 12)
      (e.trans zero.symm))
  have v : phase 2 + 1 ≠ 0 := fun w => by
    apply u
    rw [show 4 = 2 + 2 from rfl,add,eq_neg_of_add_eq_zero_left w,neg_mul_neg,one_mul]
  apply mul_left_cancel₀ v
  have a : phase 2 * phase 4 = -1 := (add 2 4).symm.trans sixth
  linear_combination a + (add 2 2)

@[simp] theorem mod (a : ℕ) : phase (a % 12) = phase a := by
  conv => rhs; rw [← Nat.mod_add_div a 12,add]
  simp only [phase,pow_mul,primitive.pow_eq_one,one_pow,mul_one]

theorem phase_eq {a b : ℕ} : phase a = phase b ↔ a % 12 = b % 12 := by
  refine ⟨fun e => primitive.pow_inj (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)) ?_,
    fun h => (mod a).symm.trans ((congrArg phase h).trans (mod b))⟩
  exact (mod a).trans (e.trans (mod b).symm)

theorem ne (a : ℕ) : phase a ≠ 0 := pow_ne_zero _ (primitive.ne_zero (by decide))

/-- A nonnegative exponent giving the reciprocal phase. -/
def opposite (a : ℕ) : ℕ := 12 - a % 12

@[simp] theorem opposite_phase (a : ℕ) : phase (opposite a) = (phase a)⁻¹ := by
  apply mul_left_cancel₀ (ne a)
  rw [mul_inv_cancel₀ (ne a),← mod a,← add]
  unfold opposite
  rw [Nat.add_sub_of_le (Nat.mod_lt a (by decide)).le,period]

theorem cubeRoots {x : ℂ} (h : x^3 = 1) : ∃ i : Fin 3, phase (4 * i.val) = x := by
  have p : IsPrimitiveRoot (ζ ^ 4) 3 := primitive.pow (by decide) rfl
  obtain ⟨i,hi,r⟩ := p.eq_pow_of_pow_eq_one h
  exact ⟨⟨i,hi⟩,(pow_mul _ _ _).trans r⟩

theorem cube_injective : Function.Injective fun i : Fin 3 => phase (4 * i.val) := by
  intro i j e
  have q := primitive.pow_inj (by omega : 4 * i.val < 12) (by omega : 4 * j.val < 12) e
  omega

end CatLib.TwelfthRoot

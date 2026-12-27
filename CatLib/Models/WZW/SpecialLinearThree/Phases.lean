/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:12:04 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearThree.Graph
public import CatLib.Modular.WZW.Twist

@[expose] public section

/-! # Excluding transparent weights at level four in type A₂ -/

namespace CatLib.WZW.SpecialLinearThree

/-- Three times the quadratic Casimir. -/
def exponent (i : Label) : ℕ :=
  let a := i.val 0
  let b := i.val 1
  (a+2)*(2*a+b) + (b+2)*(a+2*b)

theorem casimir (i : Label) : i.casimir = (exponent i : ℝ) / 3 := by
  have a := i.vector_system 0
  have b := i.vector_system 1
  rw [Weight.casimir_eq_sum]
  norm_num [DynkinType.rank, Fin.sum_univ_two, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.A, typeA, Matrix.of_apply] at a b ⊢
  have h₀ : i.vector.val 0 = (2*(i.val 0 : ℝ) + i.val 1) / 3 := by linarith
  have h₁ : i.vector.val 1 = ((i.val 0 : ℝ) + 2*i.val 1) / 3 := by linarith
  rw [h₀, h₁]
  unfold exponent
  push_cast
  ring

theorem twist_sq_eq_one_iff (a : Label) :
    a.twist ^ 2 = 1 ↔ a = Weight.vacuum typeA 4 := by
  have h : a.twist ^ 2 = Complex.exp (2 * Real.pi * Complex.I / 21) ^ exponent a := by
    rw [Weight.twist, casimir, typeA, DynkinType.dualCoxeter_A, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have p : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 21)) 21 := by
    simpa using Complex.isPrimitiveRoot_exp 21 (by decide)
  rw [h, p.pow_eq_one_iff_dvd]
  exact (show ∀ i : Label, 21 ∣ exponent i ↔ i = Weight.vacuum typeA 4 by decide +kernel) a

end CatLib.WZW.SpecialLinearThree

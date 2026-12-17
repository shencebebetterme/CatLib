/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:45:53 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBLetter
public import CatLib.Modular.WZW.VectorKernel

/-! # Reciprocal letter pairs of the odd orthogonal vector representation

This omits the zero weight, whose exterior algebra contributes the
factor `1 + z` independent of the evaluation point.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Polynomial Finset
variable {n : ℕ} (hn : 2 ≤ n) (k : ℕ)

def kernel (b : Fin n → ℕ) (z : ℂ) : ℂ :=
  ∏ j, ((1 + z * letter hn k b j) * (1 + z * (letter hn k b j)⁻¹))

export VectorKernel (quadratic quadratic_eq)

def poly (b : Fin n → ℕ) : ℂ[X] := ∏ j, quadratic (letter hn k b j)

def elementary (b : Fin n → ℕ) (m : ℕ) : ℂ := (poly hn k b).coeff m

theorem eval_poly (b : Fin n → ℕ) (z : ℂ) : (poly hn k b).eval z = kernel hn k b z := by
  simp only [poly, kernel, quadratic, eval_prod, eval_mul, eval_add, eval_one, eval_X, eval_C]

theorem elementary_zero (b : Fin n → ℕ) : elementary hn k b 0 = 1 := by
  rw [elementary, coeff_zero_eq_eval_zero, eval_poly]
  simp [kernel]

end CatLib.WZW.TypeB

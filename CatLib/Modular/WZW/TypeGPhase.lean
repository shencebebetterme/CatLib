/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:02:30 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGLetter
public import CatLib.Modular.WZW.CartanFactor

/-! # Short-root eigenvalues for G₂

The positive short roots are α+2β, α+β and β, with α long.
The third roots of the basic level phase account for the short
root's squared length of two thirds.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def position (a : Fin 2 → ℕ) : Fin 3 → ℕ :=
  ![3*(a 0+1)+2*(a 1+1), 3*(a 0+1)+(a 1+1), a 1+1]

def pair (x : Fin 2 → ℤ) : (Fin 2 → ℤ) →+ ℝ where
  toFun y := G₂.levelForm.form (G₂.dynkinCoordinates.symm x) (G₂.dynkinCoordinates.symm y)
  map_zero' := by
    have he := G₂.lattice_add 0 0
    rw [add_zero, left_eq_add] at he
    rw [he, Submodule.coe_zero, map_zero]
  map_add' a b := by rw [lattice_add, Submodule.coe_add, map_add]

theorem pair_cartan (x : Fin 2 → ℤ) (i : Fin 2) :
    pair x (G₂.cartan i) = (G₂.corootScale i : ℝ)⁻¹ * x i := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [lattice_simple, map_smul, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply]

theorem pair_eps (a : Fin 2 → ℕ) (j : Fin 3) :
    3 * pair (fun i => (a i : ℤ)+1) (eps j) = (position a j : ℝ) := by
  have e₁ : eps 1 = G₂.cartan 0 + eps 2 := by decide
  have e₀ : eps 0 = eps 1 + eps 2 := by decide
  have h₀ : G₂.corootScale 0 = 1 := by decide
  have h₁ : G₂.corootScale 1 = 3 := by decide
  fin_cases j <;> simp [e₀, e₁,short_degree,pair_cartan,h₀,h₁,position] <;> ring

variable (k : ℕ)

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ↑(3 * G₂.shiftedLevel k))

theorem v_primitive : IsPrimitiveRoot (v k) (3 * G₂.shiftedLevel k) :=
  Complex.isPrimitiveRoot_exp _ (by have := G₂.shiftedLevel_pos k; omega)

theorem v_ne_zero : v k ≠ 0 := Complex.exp_ne_zero _

theorem letter_eq (a : Fin 2 → ℕ) (j : Fin 3) :
    letter k a j = v k ^ position a j := by
  let x : Fin 2 → ℤ := fun i => (a i : ℤ) + 1
  have he := congrArg Complex.ofReal (pair_eps a j)
  change Complex.exp ((pair x (eps j) / G₂.shiftedLevel k : ℝ) *
    (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [v, ← Complex.exp_nat_mul]
  congr 1
  push_cast at he ⊢
  rw [← he, ← div_div]
  unfold x
  ring

theorem letter_zero (a : Fin 2 → ℕ) :
    letter k a 0 = v k ^ (3*(a 0+1)+2*(a 1+1)) := letter_eq k a 0

theorem letter_one (a : Fin 2 → ℕ) :
    letter k a 1 = v k ^ (3*(a 0+1)+(a 1+1)) := letter_eq k a 1

theorem letter_two (a : Fin 2 → ℕ) :
    letter k a 2 = v k ^ (a 1+1) := letter_eq k a 2

end CatLib.WZW.TypeG

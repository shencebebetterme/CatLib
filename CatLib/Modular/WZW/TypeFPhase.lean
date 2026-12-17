/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:06:44 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFLetter
public import CatLib.Modular.WZW.CartanFactor

/-! # Short-root phases of F₄

The positive short-root table uses the simple roots as a basis. The
first two nodes are long, so the first two coefficients are doubled
when computing the phase exponent. Both the basis change and the
length of every listed root are checked in the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def simpleCoeff : Fin 12 → Fin 4 → ℕ :=
  ![![1,2,3,2], ![1,2,3,1], ![1,2,2,1], ![1,1,2,1],
    ![0,1,2,1], ![1,1,1,1], ![0,1,1,1], ![1,1,1,0],
    ![0,0,1,1], ![0,1,1,0], ![0,0,0,1], ![0,0,1,0]]

theorem eps_eq : ∀ j : Fin 12, eps j =
    simpleCoeff j 0 • F₄.cartan 0 + simpleCoeff j 1 • F₄.cartan 1 +
      simpleCoeff j 2 • F₄.cartan 2 + simpleCoeff j 3 • F₄.cartan 3 := by
  decide +kernel

def position (a : Fin 4 → ℕ) (j : Fin 12) : ℕ :=
  2*simpleCoeff j 0*(a 0+1) + 2*simpleCoeff j 1*(a 1+1) +
    simpleCoeff j 2*(a 2+1) + simpleCoeff j 3*(a 3+1)

/-- Twice the basic form on a weight and a positive short root. -/
def twicePair (x : Fin 4 → ℤ) (j : Fin 12) : ℤ :=
  2*simpleCoeff j 0*x 0 + 2*simpleCoeff j 1*x 1 + simpleCoeff j 2*x 2 + simpleCoeff j 3*x 3

theorem eps_length : ∀ j : Fin 12, twicePair (eps j) j = 2 := by decide +kernel

def pair (x : Fin 4 → ℤ) : (Fin 4 → ℤ) →+ ℝ where
  toFun y := F₄.levelForm.form (F₄.dynkinCoordinates.symm x) (F₄.dynkinCoordinates.symm y)
  map_zero' := by
    have he := F₄.lattice_add 0 0
    rw [add_zero, left_eq_add] at he
    rw [he, Submodule.coe_zero, map_zero]
  map_add' a b := by rw [lattice_add, Submodule.coe_add, map_add]

theorem pair_cartan (x : Fin 4 → ℤ) (i : Fin 4) :
    pair x (F₄.cartan i) = (F₄.corootScale i : ℝ)⁻¹ * x i := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [lattice_simple, map_smul, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply]

theorem pair_eps (x : Fin 4 → ℤ) (j : Fin 12) :
    2 * pair x (eps j) = (twicePair x j : ℝ) := by
  have h₀ : F₄.corootScale 0 = 1 := by decide
  have h₁ : F₄.corootScale 1 = 1 := by decide
  have h₂ : F₄.corootScale 2 = 2 := by decide
  have h₃ : F₄.corootScale 3 = 2 := by decide
  rw [eps_eq]
  simp only [map_add, map_nsmul, pair_cartan,h₀,h₁,h₂,h₃,twicePair]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem pair_short (j : Fin 12) : pair (eps j) (eps j) = 1 := by
  have e := pair_eps (eps j) j
  rw [eps_length,Int.cast_ofNat] at e
  linarith

theorem pair_shifted (a : Fin 4 → ℕ) (j : Fin 12) :
    2 * pair (fun i => (a i : ℤ)+1) (eps j) = (position a j : ℝ) := by
  rw [pair_eps,twicePair,position]
  push_cast
  rfl

variable (k : ℕ)

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ↑(2 * F₄.shiftedLevel k))

theorem v_primitive : IsPrimitiveRoot (v k) (2 * F₄.shiftedLevel k) :=
  Complex.isPrimitiveRoot_exp _ (by have := F₄.shiftedLevel_pos k; omega)

theorem v_ne_zero : v k ≠ 0 := Complex.exp_ne_zero _

theorem letter_eq (a : Fin 4 → ℕ) (j : Fin 12) :
    letter k a j = v k ^ position a j := by
  let x : Fin 4 → ℤ := fun i => (a i : ℤ) + 1
  have he := congrArg Complex.ofReal (pair_shifted a j)
  change Complex.exp ((pair x (eps j) / F₄.shiftedLevel k : ℝ) *
    (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [v, ← Complex.exp_nat_mul]
  congr 1
  push_cast at he ⊢
  rw [← he, ← div_div]
  unfold x
  ring

end CatLib.WZW.TypeF

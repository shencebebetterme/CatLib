/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:27:41 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Letter
public import CatLib.Modular.WZW.CartanFactor

/-! # Letter phases on the E₇ minuscule orbit

The doubled inverse Cartan matrix has integral entries. The table
records twice the simple-root coordinates of each positive-height
letter. Both the basis change and the length are kernel checked.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def simpleCoeff : Fin 28 → Fin 7 → ℤ :=
  ![![2,3,4,6,5,4,3], ![2,3,4,6,5,4,1],
    ![2,3,4,6,5,2,1], ![2,3,4,6,3,2,1],
    ![2,3,4,4,3,2,1], ![2,3,2,4,3,2,1],
    ![2,1,4,4,3,2,1], ![2,1,2,4,3,2,1],
    ![2,1,2,2,3,2,1], ![2,1,2,2,1,2,1],
    ![2,1,2,2,1,0,1], ![2,1,2,2,1,0,-1],
    ![0,3,2,4,3,2,1], ![0,1,2,4,3,2,1],
    ![0,1,2,2,3,2,1], ![0,1,2,2,1,2,1],
    ![0,1,0,2,3,2,1], ![0,1,2,2,1,0,1],
    ![0,1,0,2,1,2,1], ![0,1,2,2,1,0,-1],
    ![0,1,0,2,1,0,1], ![0,1,0,0,1,2,1],
    ![0,1,0,2,1,0,-1], ![0,1,0,0,1,0,1],
    ![0,-1,0,0,1,2,1], ![0,1,0,0,1,0,-1],
    ![0,1,0,0,-1,0,1], ![0,-1,0,0,1,0,1]]

theorem eps_eq : ∀ j : Fin 28, (2 : ℕ) • eps j =
    simpleCoeff j 0 • E₇.cartan 0 + simpleCoeff j 1 • E₇.cartan 1 +
      simpleCoeff j 2 • E₇.cartan 2 + simpleCoeff j 3 • E₇.cartan 3 +
      simpleCoeff j 4 • E₇.cartan 4 + simpleCoeff j 5 • E₇.cartan 5 +
      simpleCoeff j 6 • E₇.cartan 6 := by decide +kernel

/-- Twice the basic form on a weight and a minuscule letter. -/
def twicePair (x : Fin 7 → ℤ) (j : Fin 28) : ℤ :=
  simpleCoeff j 0*x 0 + simpleCoeff j 1*x 1 + simpleCoeff j 2*x 2 +
  simpleCoeff j 3*x 3 + simpleCoeff j 4*x 4 + simpleCoeff j 5*x 5 + simpleCoeff j 6*x 6

def position (a : Fin 7 → ℕ) (j : Fin 28) : ℤ :=
  twicePair (fun i => (a i : ℤ)+1) j

theorem eps_length : ∀ j : Fin 28, twicePair (eps j) j = 3 := by decide +kernel

def pair (x : Fin 7 → ℤ) : (Fin 7 → ℤ) →+ ℝ where
  toFun y := E₇.levelForm.form (E₇.dynkinCoordinates.symm x) (E₇.dynkinCoordinates.symm y)
  map_zero' := by
    have he := E₇.lattice_add 0 0
    rw [add_zero, left_eq_add] at he
    rw [he, Submodule.coe_zero, map_zero]
  map_add' a b := by rw [lattice_add, Submodule.coe_add, map_add]

theorem pair_cartan (x : Fin 7 → ℤ) (i : Fin 7) :
    pair x (E₇.cartan i) = (E₇.corootScale i : ℝ)⁻¹ * x i := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [lattice_simple, map_smul, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply]

theorem pair_eps (x : Fin 7 → ℤ) (j : Fin 28) :
    2 * pair x (eps j) = (twicePair x j : ℝ) := by
  have hs : ∀ i, E₇.corootScale i = 1 := by decide
  have e := congrArg (pair x) (eps_eq j)
  simp only [map_add, map_nsmul, map_zsmul, pair_cartan, hs] at e
  simp only [zsmul_eq_mul, nsmul_eq_mul] at e
  simp only [twicePair]
  push_cast at e ⊢
  simpa using e

theorem pair_letter (j : Fin 28) : pair (eps j) (eps j) = 3 / 2 := by
  have e := pair_eps (eps j) j
  rw [eps_length,Int.cast_ofNat] at e
  linarith

theorem pair_shifted (a : Fin 7 → ℕ) (j : Fin 28) :
    2 * pair (fun i => (a i : ℤ)+1) (eps j) = (position a j : ℝ) := by
  exact pair_eps _ _

variable (k : ℕ)

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ↑(2 * E₇.shiftedLevel k))

theorem v_primitive : IsPrimitiveRoot (v k) (2 * E₇.shiftedLevel k) :=
  Complex.isPrimitiveRoot_exp _ (by have := E₇.shiftedLevel_pos k; omega)

theorem v_ne_zero : v k ≠ 0 := Complex.exp_ne_zero _

theorem letter_eq (a : Fin 7 → ℕ) (j : Fin 28) :
    letter k a j = v k ^ position a j := by
  let x : Fin 7 → ℤ := fun i => (a i : ℤ) + 1
  have he := congrArg Complex.ofReal (pair_shifted a j)
  change Complex.exp ((pair x (eps j) / E₇.shiftedLevel k : ℝ) *
    (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [v, ← Complex.exp_int_mul]
  congr 1
  push_cast at he ⊢
  rw [← he, ← div_div]
  unfold x
  ring

end CatLib.WZW.TypeE7

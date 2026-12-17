/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:53:58 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Letter
public import CatLib.Modular.WZW.CartanFactor

/-! # Letter phases on the E₈ roots

The inverse Cartan matrix has integral entries. The table
records the simple-root coordinates of each positive-height
letter. Both the basis change and the length are kernel checked.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def simpleCoeff : Fin 120 → Fin 8 → ℤ :=
  ![![2,3,4,6,5,4,3,2],![2,3,4,6,5,4,3,1],![2,3,4,6,5,4,2,1],
    ![2,3,4,6,5,3,2,1],![2,3,4,6,4,3,2,1],![2,3,4,5,4,3,2,1],
    ![2,2,4,5,4,3,2,1],![2,3,3,5,4,3,2,1],![2,2,3,5,4,3,2,1],
    ![1,3,3,5,4,3,2,1],![1,2,3,5,4,3,2,1],![2,2,3,4,4,3,2,1],
    ![1,2,3,4,4,3,2,1],![2,2,3,4,3,3,2,1],![1,2,2,4,4,3,2,1],
    ![1,2,3,4,3,3,2,1],![2,2,3,4,3,2,2,1],![1,2,2,4,3,3,2,1],
    ![1,2,3,4,3,2,2,1],![2,2,3,4,3,2,1,1],![1,2,2,3,3,3,2,1],
    ![1,2,2,4,3,2,2,1],![1,2,3,4,3,2,1,1],![2,2,3,4,3,2,1,0],
    ![1,1,2,3,3,3,2,1],![1,2,2,3,3,2,2,1],![1,2,2,4,3,2,1,1],
    ![1,2,3,4,3,2,1,0],![1,1,2,3,3,2,2,1],![1,2,2,3,2,2,2,1],
    ![1,2,2,3,3,2,1,1],![1,2,2,4,3,2,1,0],![1,1,2,3,2,2,2,1],
    ![1,1,2,3,3,2,1,1],![1,2,2,3,2,2,1,1],![1,2,2,3,3,2,1,0],
    ![1,1,2,2,2,2,2,1],![1,1,2,3,2,2,1,1],![1,1,2,3,3,2,1,0],
    ![1,2,2,3,2,1,1,1],![1,2,2,3,2,2,1,0],![1,1,1,2,2,2,2,1],
    ![1,1,2,2,2,2,1,1],![1,1,2,3,2,1,1,1],![1,1,2,3,2,2,1,0],
    ![1,2,2,3,2,1,1,0],![0,1,1,2,2,2,2,1],![1,1,1,2,2,2,1,1],
    ![1,1,2,2,2,1,1,1],![1,1,2,2,2,2,1,0],![1,1,2,3,2,1,1,0],
    ![1,2,2,3,2,1,0,0],![0,1,1,2,2,2,1,1],![1,1,1,2,2,1,1,1],
    ![1,1,1,2,2,2,1,0],![1,1,2,2,1,1,1,1],![1,1,2,2,2,1,1,0],
    ![1,1,2,3,2,1,0,0],![0,1,1,2,2,1,1,1],![0,1,1,2,2,2,1,0],
    ![1,1,1,2,1,1,1,1],![1,1,1,2,2,1,1,0],![1,1,2,2,1,1,1,0],
    ![1,1,2,2,2,1,0,0],![0,1,1,2,1,1,1,1],![0,1,1,2,2,1,1,0],
    ![1,1,1,1,1,1,1,1],![1,1,1,2,1,1,1,0],![1,1,1,2,2,1,0,0],
    ![1,1,2,2,1,1,0,0],![0,1,1,1,1,1,1,1],![0,1,1,2,1,1,1,0],
    ![0,1,1,2,2,1,0,0],![1,0,1,1,1,1,1,1],![1,1,1,1,1,1,1,0],
    ![1,1,1,2,1,1,0,0],![1,1,2,2,1,0,0,0],![0,0,1,1,1,1,1,1],
    ![0,1,0,1,1,1,1,1],![0,1,1,1,1,1,1,0],![0,1,1,2,1,1,0,0],
    ![1,0,1,1,1,1,1,0],![1,1,1,1,1,1,0,0],![1,1,1,2,1,0,0,0],
    ![0,0,0,1,1,1,1,1],![0,0,1,1,1,1,1,0],![0,1,0,1,1,1,1,0],
    ![0,1,1,1,1,1,0,0],![0,1,1,2,1,0,0,0],![1,0,1,1,1,1,0,0],
    ![1,1,1,1,1,0,0,0],![0,0,0,0,1,1,1,1],![0,0,0,1,1,1,1,0],
    ![0,0,1,1,1,1,0,0],![0,1,0,1,1,1,0,0],![0,1,1,1,1,0,0,0],
    ![1,0,1,1,1,0,0,0],![1,1,1,1,0,0,0,0],![0,0,0,0,0,1,1,1],
    ![0,0,0,0,1,1,1,0],![0,0,0,1,1,1,0,0],![0,0,1,1,1,0,0,0],
    ![0,1,0,1,1,0,0,0],![0,1,1,1,0,0,0,0],![1,0,1,1,0,0,0,0],
    ![0,0,0,0,0,0,1,1],![0,0,0,0,0,1,1,0],![0,0,0,0,1,1,0,0],
    ![0,0,0,1,1,0,0,0],![0,0,1,1,0,0,0,0],![0,1,0,1,0,0,0,0],
    ![1,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0],
    ![0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0],
    ![0,0,1,0,0,0,0,0],![0,1,0,0,0,0,0,0],![1,0,0,0,0,0,0,0]]

theorem eps_eq : ∀ j : Fin 120, eps j =
    simpleCoeff j 0 • E₈.cartan 0 + simpleCoeff j 1 • E₈.cartan 1 +
      simpleCoeff j 2 • E₈.cartan 2 + simpleCoeff j 3 • E₈.cartan 3 +
      simpleCoeff j 4 • E₈.cartan 4 + simpleCoeff j 5 • E₈.cartan 5 +
      simpleCoeff j 6 • E₈.cartan 6 + simpleCoeff j 7 • E₈.cartan 7 := by decide +kernel

/-- The basic form on a weight and a root. -/
def rootPair (x : Fin 8 → ℤ) (j : Fin 120) : ℤ :=
  simpleCoeff j 0*x 0 + simpleCoeff j 1*x 1 + simpleCoeff j 2*x 2 +
  simpleCoeff j 3*x 3 + simpleCoeff j 4*x 4 + simpleCoeff j 5*x 5 + simpleCoeff j 6*x 6 + simpleCoeff j 7*x 7

def position (a : Fin 8 → ℕ) (j : Fin 120) : ℤ :=
  rootPair (fun i => (a i : ℤ)+1) j

theorem eps_length : ∀ j : Fin 120, rootPair (eps j) j = 2 := by decide +kernel

def pair (x : Fin 8 → ℤ) : (Fin 8 → ℤ) →+ ℝ where
  toFun y := E₈.levelForm.form (E₈.dynkinCoordinates.symm x) (E₈.dynkinCoordinates.symm y)
  map_zero' := by
    have he := E₈.lattice_add 0 0
    rw [add_zero, left_eq_add] at he
    rw [he, Submodule.coe_zero, map_zero]
  map_add' a b := by rw [lattice_add, Submodule.coe_add, map_add]

theorem pair_cartan (x : Fin 8 → ℤ) (i : Fin 8) :
    pair x (E₈.cartan i) = (E₈.corootScale i : ℝ)⁻¹ * x i := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [lattice_simple, map_smul, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply]

theorem pair_eps (x : Fin 8 → ℤ) (j : Fin 120) :
    pair x (eps j) = (rootPair x j : ℝ) := by
  have hs : ∀ i, E₈.corootScale i = 1 := by decide
  have e := congrArg (pair x) (eps_eq j)
  simp only [map_add, map_zsmul, pair_cartan, hs] at e
  simp only [zsmul_eq_mul] at e
  simp only [rootPair]
  push_cast at e ⊢
  simpa using e

theorem pair_letter (j : Fin 120) : pair (eps j) (eps j) = 2 := by
  have e := pair_eps (eps j) j
  rw [eps_length,Int.cast_ofNat] at e
  linarith

theorem pair_shifted (a : Fin 8 → ℕ) (j : Fin 120) :
    pair (fun i => (a i : ℤ)+1) (eps j) = (position a j : ℝ) := by
  exact pair_eps _ _

variable (k : ℕ)

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ↑(E₈.shiftedLevel k))

theorem v_primitive : IsPrimitiveRoot (v k) (E₈.shiftedLevel k) :=
  Complex.isPrimitiveRoot_exp _ (by have := E₈.shiftedLevel_pos k; omega)

theorem v_ne_zero : v k ≠ 0 := Complex.exp_ne_zero _

theorem letter_eq (a : Fin 8 → ℕ) (j : Fin 120) :
    letter k a j = v k ^ position a j := by
  let x : Fin 8 → ℤ := fun i => (a i : ℤ) + 1
  have he := congrArg Complex.ofReal (pair_shifted a j)
  change Complex.exp ((pair x (eps j) / E₈.shiftedLevel k : ℝ) *
    (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [v, ← Complex.exp_int_mul]
  congr 1
  push_cast at he ⊢
  rw [← he]
  unfold x
  ring

end CatLib.WZW.TypeE8

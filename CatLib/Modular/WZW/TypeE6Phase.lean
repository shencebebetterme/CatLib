/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:36:44 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Letter
public import CatLib.Modular.WZW.CartanFactor

/-! # Letter phases on the E₆ minuscule orbit

The tripled inverse Cartan matrix has integral entries. The table
records triple the simple-root coordinates of each letter. Both the basis change and the length are kernel checked.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def simpleCoeff : Fin 27 → Fin 6 → ℤ :=
  ![![4,3,5,6,4,2], ![1,3,5,6,4,2], ![1,3,2,6,4,2],
    ![1,3,2,3,4,2], ![1,3,2,3,1,2], ![1,3,2,3,1,-1],
    ![1,0,2,3,4,2], ![1,0,2,3,1,2], ![1,0,2,3,1,-1],
    ![1,0,2,0,1,2], ![1,0,2,0,1,-1], ![1,0,-1,0,1,2],
    ![1,0,2,0,-2,-1], ![1,0,-1,0,1,-1], ![-2,0,-1,0,1,2],
    ![1,0,-1,0,-2,-1], ![-2,0,-1,0,1,-1], ![1,0,-1,-3,-2,-1],
    ![-2,0,-1,0,-2,-1], ![-2,0,-1,-3,-2,-1], ![-2,0,-4,-3,-2,-1],
    ![1,-3,-1,-3,-2,-1], ![-2,-3,-1,-3,-2,-1], ![-2,-3,-4,-3,-2,-1],
    ![-2,-3,-4,-6,-2,-1], ![-2,-3,-4,-6,-5,-1], ![-2,-3,-4,-6,-5,-4]]

theorem eps_eq : ∀ j : Fin 27, (3 : ℕ) • eps j =
    simpleCoeff j 0 • E₆.cartan 0 + simpleCoeff j 1 • E₆.cartan 1 +
      simpleCoeff j 2 • E₆.cartan 2 + simpleCoeff j 3 • E₆.cartan 3 +
      simpleCoeff j 4 • E₆.cartan 4 + simpleCoeff j 5 • E₆.cartan 5 := by decide +kernel

/-- Three times the basic form on a weight and a minuscule letter. -/
def triplePair (x : Fin 6 → ℤ) (j : Fin 27) : ℤ :=
  simpleCoeff j 0*x 0 + simpleCoeff j 1*x 1 + simpleCoeff j 2*x 2 +
  simpleCoeff j 3*x 3 + simpleCoeff j 4*x 4 + simpleCoeff j 5*x 5

def position (a : Fin 6 → ℕ) (j : Fin 27) : ℤ :=
  triplePair (fun i => (a i : ℤ)+1) j

theorem eps_length : ∀ j : Fin 27, triplePair (eps j) j = 4 := by decide +kernel

def pair (x : Fin 6 → ℤ) : (Fin 6 → ℤ) →+ ℝ where
  toFun y := E₆.levelForm.form (E₆.dynkinCoordinates.symm x) (E₆.dynkinCoordinates.symm y)
  map_zero' := by
    have he := E₆.lattice_add 0 0
    rw [add_zero, left_eq_add] at he
    rw [he, Submodule.coe_zero, map_zero]
  map_add' a b := by rw [lattice_add, Submodule.coe_add, map_add]

theorem pair_cartan (x : Fin 6 → ℤ) (i : Fin 6) :
    pair x (E₆.cartan i) = (E₆.corootScale i : ℝ)⁻¹ * x i := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [lattice_simple, map_smul, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply]

theorem pair_eps (x : Fin 6 → ℤ) (j : Fin 27) :
    3 * pair x (eps j) = (triplePair x j : ℝ) := by
  have hs : ∀ i, E₆.corootScale i = 1 := by decide
  have e := congrArg (pair x) (eps_eq j)
  simp only [map_add, map_nsmul, map_zsmul, pair_cartan, hs] at e
  simp only [zsmul_eq_mul, nsmul_eq_mul] at e
  simp only [triplePair]
  push_cast at e ⊢
  simpa using e

theorem pair_letter (j : Fin 27) : pair (eps j) (eps j) = 4 / 3 := by
  have e := pair_eps (eps j) j
  rw [eps_length,Int.cast_ofNat] at e
  linarith

theorem pair_shifted (a : Fin 6 → ℕ) (j : Fin 27) :
    3 * pair (fun i => (a i : ℤ)+1) (eps j) = (position a j : ℝ) := by
  exact pair_eps _ _

variable (k : ℕ)

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ↑(3 * E₆.shiftedLevel k))

theorem v_primitive : IsPrimitiveRoot (v k) (3 * E₆.shiftedLevel k) :=
  Complex.isPrimitiveRoot_exp _ (by have := E₆.shiftedLevel_pos k; omega)

theorem v_ne_zero : v k ≠ 0 := Complex.exp_ne_zero _

theorem letter_eq (a : Fin 6 → ℕ) (j : Fin 27) :
    letter k a j = v k ^ position a j := by
  let x : Fin 6 → ℤ := fun i => (a i : ℤ) + 1
  have he := congrArg Complex.ofReal (pair_shifted a j)
  change Complex.exp ((pair x (eps j) / E₆.shiftedLevel k : ℝ) *
    (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [v, ← Complex.exp_int_mul]
  congr 1
  push_cast at he ⊢
  rw [← he, ← div_div]
  unfold x
  ring

def signedPosition (a : Fin 6 → ℕ) (s : Bool) (i : Fin 27) : ℤ :=
  if s then position a i else -position a i

def phase (a : Fin 6 → ℕ) (s : Bool) (i : Fin 27) : ℂ :=
  if s then letter k a i else (letter k a i)⁻¹

theorem phase_eq (a : Fin 6 → ℕ) (s : Bool) (i : Fin 27) :
    phase k a s i = v k ^ signedPosition a s i := by
  cases s <;> simp [phase,signedPosition,letter_eq,zpow_neg]

theorem pair_step (s : Bool) (i : Fin 27) : pair (step (s,i)) (step (s,i)) = 4 / 3 := by
  cases s
  · change pair (-eps i) (-eps i) = _
    rw [map_neg]
    have e : pair (-eps i) (eps i) = -pair (eps i) (eps i) := by
      apply mul_left_cancel₀ (show (3 : ℝ) ≠ 0 by norm_num)
      rw [pair_eps,mul_neg,pair_eps]
      simp [triplePair]
      ring
    rw [e,neg_neg,pair_letter]
  · exact pair_letter i

theorem pair_signed (a : Fin 6 → ℕ) (s : Bool) (i : Fin 27) :
    3 * pair (fun j => (a j : ℤ)+1) (step (s,i)) = (signedPosition a s i : ℝ) := by
  cases s <;> simp [signedPosition,step,pair_shifted]

end CatLib.WZW.TypeE6

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:06:07 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue

/-! # The vector letters of type A -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open DynkinType
variable {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
local notation "T" => A n hn

/-- The vector weights, in order from highest to lowest. -/
def eps (j : Fin (n+1)) : Fin n → ℤ :=
  fun i => (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0)

theorem eps_step (i : Fin n) :
    eps i.succ + (T).cartan i = eps i.castSucc := by
  ext j
  simp only [eps, cartan, CartanMatrix.A, Matrix.of_apply, Pi.add_apply,
    Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

theorem sum_eps : ∑ j : Fin (n+1), eps j = 0 := by
  ext i
  simp [Finset.sum_apply, eps, Finset.sum_sub_distrib]

/-- The eigenvalue of a vector letter at an arbitrary shifted label. -/
def letter (a : Fin n → ℕ) (j : Fin (n+1)) : ℂ :=
  (T).probePhase k a ((T).dynkinCoordinates.symm (eps j))

theorem letter_ne_zero (a : Fin n → ℕ) (j : Fin (n+1)) :
    letter hn k a j ≠ 0 := Complex.exp_ne_zero _

def u : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) /
  (((n : ℂ) + 1) * (T).shiftedLevel k))

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (T).shiftedLevel k)

theorem u_ne_zero : u hn k ≠ 0 := Complex.exp_ne_zero _

theorem v_ne_one : v hn k ≠ 1 := by
  let κ := (T).shiftedLevel k
  have hp : 1 < κ := (T).one_lt_dualCoxeter.trans_le (Nat.le_add_left _ _)
  have he : orderOf (v hn k) = κ := (Complex.isPrimitiveRoot_exp κ (by omega)).eq_orderOf.symm
  intro h
  rw [h, orderOf_one] at he
  omega

end CatLib.WZW.TypeA

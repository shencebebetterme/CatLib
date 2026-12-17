/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:28:16 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Phase
public import CatLib.Modular.WZW.ClosedTwist
public import CatLib.Modular.WZW.Gaussian

/-! # Minuscule contributions to the ribbon twist in E₇ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem casimir_shift {k l : ℕ} (a : Weight .E₇ k) (x : Weight .E₇ l) (i : Fin 28)
    (h : x.degree = a.degree + eps i) :
    x.casimir = a.casimir + (position a.val i : ℝ) + 3/2 := by
  let u := E₇.dynkinCoordinates.symm (eps i)
  have he : x.shifted = a.shifted + u := by
    apply E₇.dynkinCoordinates.injective
    rw [coordinates_add]
    have e : E₇.dynkinCoordinates u = eps i := E₇.dynkinCoordinates.apply_symm_apply _
    rw [e]
    ext j
    have hj := congrFun h j
    change (x.val j : ℤ) = (a.val j : ℤ) + eps i j at hj
    rw [Pi.add_apply, Weight.coordinates_shifted, Weight.coordinates_shifted, hj, add_right_comm]
  have hs : E₇.levelForm.form u u = 3/2 := pair_letter i
  have hp : 2 * E₇.levelForm.form a.shifted u = (position a.val i : ℝ) :=
    pair_shifted a.val i
  have e := x.shifted_norm
  rw [he,Submodule.coe_add,map_add,LinearMap.map_add₂,LinearMap.map_add₂,
    E₇.levelForm.symmetric.eq u a.shifted, hs,a.shifted_norm] at e
  linarith

def u (k : ℕ) : ℂ :=
  Complex.exp (3 * (Real.pi : ℂ) * Complex.I / ↑(2 * E₇.shiftedLevel k))

theorem u_ne_zero (k : ℕ) : u k ≠ 0 := Complex.exp_ne_zero _

theorem twist_shift (k : ℕ) (a : Weight .E₇ k) (x : Weight .E₇ (k+1)) (i : Fin 28)
    (h : x.degree = a.degree + eps i) :
    closedTwist k x = a.twist * (u k * letter k a.val i) := by
  rw [closedTwist,Weight.twist,casimir_shift a x i h,letter_eq,u,v,← Complex.exp_int_mul,
    ← Complex.exp_add,← Complex.exp_add,shiftedLevel]
  congr 1
  push_cast
  rw [← div_div, ← div_div _ 2]
  ring

end CatLib.WZW.TypeE7

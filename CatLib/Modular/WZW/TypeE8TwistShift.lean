/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:54:24 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Phase
public import CatLib.Modular.WZW.ClosedTwist
public import CatLib.Modular.WZW.Gaussian

/-! # Root contributions to the ribbon twist in E₈ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem casimir_shift {k l : ℕ} (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) :
    x.casimir = a.casimir + 2 * (position a.val i : ℝ) + 2 := by
  let u := E₈.dynkinCoordinates.symm (eps i)
  have he : x.shifted = a.shifted + u := by
    apply E₈.dynkinCoordinates.injective
    rw [coordinates_add]
    have e : E₈.dynkinCoordinates u = eps i := E₈.dynkinCoordinates.apply_symm_apply _
    rw [e]
    ext j
    have hj := congrFun h j
    change (x.val j : ℤ) = (a.val j : ℤ) + eps i j at hj
    rw [Pi.add_apply, Weight.coordinates_shifted, Weight.coordinates_shifted, hj, add_right_comm]
  have hs : E₈.levelForm.form u u = 2 := pair_letter i
  have hp : E₈.levelForm.form a.shifted u = (position a.val i : ℝ) :=
    pair_shifted a.val i
  have e := x.shifted_norm
  rw [he,Submodule.coe_add,map_add,LinearMap.map_add₂,LinearMap.map_add₂,
    E₈.levelForm.symmetric.eq u a.shifted, hs,a.shifted_norm] at e
  linarith

theorem twist_shift (k : ℕ) (a : Weight .E₈ k) (x : Weight .E₈ (k+1)) (i : Fin 120)
    (h : x.degree = a.degree + eps i) :
    closedTwist k x = a.twist * v k ^ (position a.val i + 1) := by
  rw [closedTwist,Weight.twist,casimir_shift a x i h,v,← Complex.exp_int_mul,
    ← Complex.exp_add,shiftedLevel]
  congr 1
  push_cast
  ring

end CatLib.WZW.TypeE8

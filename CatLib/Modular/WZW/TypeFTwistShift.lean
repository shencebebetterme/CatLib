/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:07:18 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFPhase
public import CatLib.Modular.WZW.ClosedTwist
public import CatLib.Modular.WZW.Gaussian

/-! # Short-root contributions to the ribbon twist in F₄ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem casimir_shift {k l : ℕ} (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) :
    x.casimir = a.casimir + (position a.val i : ℝ) + 1 := by
  let u := F₄.dynkinCoordinates.symm (eps i)
  have he : x.shifted = a.shifted + u := by
    apply F₄.dynkinCoordinates.injective
    rw [coordinates_add]
    have e : F₄.dynkinCoordinates u = eps i := F₄.dynkinCoordinates.apply_symm_apply _
    rw [e]
    ext j
    have hj := congrFun h j
    change (x.val j : ℤ) = (a.val j : ℤ) + eps i j at hj
    rw [Pi.add_apply, Weight.coordinates_shifted, Weight.coordinates_shifted, hj, add_right_comm]
  have hs : F₄.levelForm.form u u = 1 := pair_short i
  have hp : 2 * F₄.levelForm.form a.shifted u = (position a.val i : ℝ) :=
    pair_shifted a.val i
  have e := x.shifted_norm
  rw [he,Submodule.coe_add,map_add,LinearMap.map_add₂,LinearMap.map_add₂,
    F₄.levelForm.symmetric.eq u a.shifted, hs,a.shifted_norm] at e
  linarith

theorem twist_shift (k : ℕ) (a : Weight .F₄ k) (x : Weight .F₄ (k+1)) (i : Fin 12)
    (h : x.degree = a.degree + eps i) :
    closedTwist k x = a.twist * (v k * letter k a.val i) := by
  rw [closedTwist,Weight.twist,casimir_shift a x i h,letter_eq,v,← Complex.exp_nat_mul,
    ← Complex.exp_add,← Complex.exp_add,shiftedLevel]
  congr 1
  push_cast
  rw [← div_div]
  ring

end CatLib.WZW.TypeF

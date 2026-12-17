/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:37:21 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Phase
public import CatLib.Modular.WZW.ClosedTwist
public import CatLib.Modular.WZW.Gaussian

/-! # Twist phases for the two minuscule orbits of E₆

Each of the 54 signed steps has squared norm 4/3. The corresponding
twist ratio is therefore the letter phase times the square of the
primitive root of order three times the shifted level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem casimir_shift {k l : ℕ} (a : Weight .E₆ k) (x : Weight .E₆ l)
    (s : Bool) (i : Fin 27) (h : x.degree = a.degree + step (s,i)) :
    x.casimir = a.casimir + 2 * (signedPosition a.val s i : ℝ) / 3 + 4 / 3 := by
  let u := E₆.dynkinCoordinates.symm (step (s,i))
  have he : x.shifted = a.shifted + u := by
    apply E₆.dynkinCoordinates.injective
    rw [coordinates_add]
    have e : E₆.dynkinCoordinates u = step (s,i) := E₆.dynkinCoordinates.apply_symm_apply _
    rw [e]
    ext j
    have hj := congrFun h j
    change (x.val j : ℤ) = (a.val j : ℤ) + step (s,i) j at hj
    rw [Pi.add_apply,Weight.coordinates_shifted,Weight.coordinates_shifted,hj,add_right_comm]
  have hs : E₆.levelForm.form u u = 4 / 3 := pair_step s i
  have hp : 3 * E₆.levelForm.form a.shifted u = (signedPosition a.val s i : ℝ) :=
    pair_signed a.val s i
  have e := x.shifted_norm
  rw [he,Submodule.coe_add,map_add,LinearMap.map_add₂,LinearMap.map_add₂,
    E₆.levelForm.symmetric.eq u a.shifted,hs,a.shifted_norm] at e
  linarith

theorem twist_shift (k : ℕ) (a : Weight .E₆ k) (x : Weight .E₆ (k+1))
    (s : Bool) (i : Fin 27) (h : x.degree = a.degree + step (s,i)) :
    closedTwist k x = a.twist * (v k ^ 2 * phase k a.val s i) := by
  rw [closedTwist,Weight.twist,casimir_shift a x s i h,phase_eq,v,
    ← Complex.exp_int_mul,← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_add,shiftedLevel]
  congr 1
  push_cast
  rw [← div_div _ 3]
  ring

end CatLib.WZW.TypeE6

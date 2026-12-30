/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:59:19 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.NormalForm

/-! # The case of two distinct projective characters -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {R : Data} {ε : ℂ} (h : Form R ε)
  (a : act R 1 = action (zeta R) true 1)
include h a

theorem paired_zeros : cap R 0 0 = 0 ∧ cap R 1 1 = 0 := by
  have e := h.phaseAction_pairing h.vac 1
  change act R 1 * cap R = cap R * (act R 2)ᵀ at e
  rw [a,act_formula h a,action_one,action_two,ite_eq_left rfl,ite_eq_left rfl,
    diagonal_transpose] at e
  have f := congrFun (congrFun e 0) 0
  have g := congrFun (congrFun e 1) 1
  rw [diagonal_mul,mul_diagonal] at f g
  change 1 * cap R 0 0 = cap R 0 0 * zeta R at f
  change zeta R * cap R 1 1 = cap R 1 1 * 1 at g
  have nz : zeta R - 1 ≠ 0 := sub_ne_zero.mpr h.cubic.ne_one
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination -f
  · apply mul_left_cancel₀ nz
    linear_combination g

theorem paired_rotation : rot R = rot R 0 0 • (1:Mat) := by
  have e := h.phaseAction_rotation h.vac 1
  change act R 1 * rot R = rot R * act R 1 at e
  rw [a,action_one,ite_eq_left rfl] at e
  have j := diagonal_of_intertwines (Ne.symm h.cubic.ne_one) e
  have q : cap R 0 1 ≠ 0 := by
    intro t
    have u : IsUnit (cap R) := (h.reduced_units h.vac).2.1
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two] at u
    simp [(paired_zeros h a).1,t] at u
  have p := h.rotation_pairing h.vac
  change rot R * cap R = cap R * (rot R)ᵀ at p
  rw [j,diagonal_transpose] at p
  have w := congrFun (congrFun p 0) 1
  rw [diagonal_mul,mul_diagonal,mul_comm] at w
  have w' : rot R 0 0 = rot R 1 1 := mul_left_cancel₀ q w
  exact j.trans (by rw [← w',diagonal_scalar])

theorem paired_select : Selected R ε := by
  have z := paired_zeros h a
  obtain ⟨U,⟨v,uv⟩,w⟩ := scale_hyperbolic
    (h.reduced_units h.vac).2.1 (h.pairing_transpose h.vac h.sign h.mass) z.1 z.2
  obtain ⟨b,s⟩ := sign_choice h.sign
  let c : Choice := ⟨b,true,0,0⟩
  let η := (factor R ε)⁻¹ * rot R 0 0
  have pn : factor R ε * η = rot R 0 0 := mul_inv_cancel_left₀ (factor_ne h) _
  have r : η ^ 3 = zeta R := by
    have e := rot_scaled_cube h a
    rw [paired_rotation h a,smul_smul,smul_pow,one_pow,ite_eq_left rfl] at e
    simpa only [Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] using congrFun (congrFun e 0) 0
  refine select h U c η s (by simp [c,Choice.Valid]) r ?_ ?_ ?_
  · change U.val * act R 1 = action _ true 1 * U.val
    rw [a,action_one,ite_eq_left rfl,uv,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  · have e : c.rotation (zeta R) η = rot R 0 0 • (1:Mat) := by
      rw [← pn,← diagonal_scalar]
      simp only [Choice.rotation,show c.sign = ε from Eq.symm s]
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [e,← paired_rotation h a]
    have j := paired_rotation h a
    conv_lhs => rw [j]
    conv_rhs => rw [j]
    rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  · change _ = hyperbolic c.sign
    rw [← show ε = c.sign from s]
    exact w

end CatLib.IzumiXu.Classification.Double

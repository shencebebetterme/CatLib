/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:51:51 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.DiagonalAction

/-! # The cubic equation of the reduced rotation -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Scalar prefactor of the vacuum rotation in the positive model. -/
def base (z : ℂ) := (1-z)/3

theorem base_ne {z : ℂ} (h : Cubic z) : base z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h.ne_one.symm) (by norm_num)

def gauss (z : ℂ) (p : Bool) : ℂ :=
  (3 * (1 + 2*z)) * (if p then z ^ 2 else 1)

theorem gauss_scale {z : ℂ} (c : Cubic z) (p : Bool) :
    gauss z p * (base z ^ 3 * (if p then z else 1)) = 1 := by
  have t : 3 * (1 + 2*z) * base z ^ 3 = 1 := by
    unfold Cubic at c
    unfold base
    linear_combination (-2*z^2+7*z-8) * c / 9
  unfold gauss
  cases p
  · simpa using t
  · simp only [ite_true]
    rw [mul_mul_mul_comm,t,← pow_succ,c.cube,one_mul]

theorem sum_phase {z : ℂ} (h : Cubic z) (p : Bool) (d : Copy) :
    (∑ a : Group, ∑ b : Group, phase z (-(b*a)) *
      (phase z (-exponent p b d) * phase z (-exponent p a d))) = gauss z p := by
  have e (a b c : Group) :
      -(b*a) + (-( -(b*b) + b*c) + -( -(a*a) + a*c)) = (a+b)*(a+b) - (a+b)*c := by
    revert a b c
    decide +kernel
  simp_rw [← h.phase_add,exponent,e]
  let F (a : Group) := phase z (a*a - a * charge p d)
  change (∑ a : Group, ∑ b : Group, F (a+b)) = _
  have w (a : Group) : (∑ b : Group, F (a+b)) = ∑ b : Group, F b :=
    Equiv.sum_comp (Equiv.addLeft a) F
  simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Group,Fintype.card_fin,
    Nat.cast_ofNat,Fin.sum_univ_three]
  unfold F gauss
  cases p
  · change 3 * (1 + z + z) = 3 * (1 + 2*z) * 1
    ring
  · fin_cases d
    · change 3 * (1 + 1 + z^2) = 3 * (1+2*z) * z^2
      linear_combination -6 * h.cube
    · change 3 * (1 + z^2 + 1) = 3 * (1+2*z) * z^2
      linear_combination -6 * h.cube

variable {R : Data} {ε : ℂ} (h : Form R ε)
include h

theorem act_inv {p : Bool} (a : act R 1 = action (zeta R) p 1) (g : Group) :
    (act R g)⁻¹ = diagonal (fun d => phase (zeta R) (-exponent p g d)) := by
  apply Matrix.inv_eq_right_inv
  rw [act_formula h a,action,Matrix.diagonal_mul_diagonal]
  have q (d : Copy) :
      phase (zeta R) (exponent p g d) * phase (zeta R) (-exponent p g d) = 1 := by
    rw [← h.cubic.phase_add,add_neg_cancel]
    rfl
  simp [q]

theorem sum_phase_matrix {p : Bool} (a : act R 1 = action (zeta R) p 1) :
    (∑ i : Group, ∑ j : Group,
      S.gXg R (-j) i • ((act R j)⁻¹ * (act R i)⁻¹)) = gauss (zeta R) p • (1 : Mat) := by
  ext d e
  have pair (i j : Group) : S.gXg R (-j) i = phase (zeta R) (-(j*i)) := by
    rw [h.pair,neg_mul]
  simp_rw [pair,act_inv h a,diagonal_mul_diagonal]
  by_cases eq : d = e
  · subst e
    simpa [Matrix.sum_apply] using sum_phase h.cubic p d
  · simp [Matrix.sum_apply,eq]

theorem rot_inv_act (a : Group) : rot R * (act R a)⁻¹ = (act R a)⁻¹ * rot R := by
  have w := (Matrix.isUnit_iff_isUnit_det _).mp (h.phaseAction_unit a)
  apply (h.phaseAction_unit a).mul_right_inj.mp
  change act R a * _ = act R a * _
  rw [← mul_assoc,← mul_assoc (act R a),h.phaseAction_rotation h.vac,
    mul_assoc,mul_nonsing_inv _ w,mul_one,one_mul]

local notation "J" => S.rotation R 0
open NearGroup

theorem rotation_summand (i j : Group) :
    block coord J 0 j * block coord J j i * rot R =
      (S.gXg R (-j) i • ((act R j)⁻¹ * (act R i)⁻¹)) * rot R ^ 3 := by
  rw [h.rotation_translate h.vac j i,h.rotation_corner' h.vac,
    h.rotation_corner' h.vac,← h.phase_neg,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  change _ • (((act R j)⁻¹ * rot R) * ((act R i)⁻¹ * rot R) * rot R) = _
  rw [mul_assoc ((act R j)⁻¹),← mul_assoc (rot R),rot_inv_act h]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem rot_equation {p : Bool} (a : act R 1 = action (zeta R) p 1) :
    gauss (zeta R) p • (rot R ^ 3) = ε • (1 : Mat) := by
  have e := congrArg (fun H => block coord H 0 0) (h.rotation_cube h.vac h.sign h.mass)
  rw [pow_succ,pow_two,block_mul,block_smul,block_one,ite_eq_left rfl] at e
  simp only [block_mul,Finset.sum_mul,h.rotation_zero h.vac] at e
  rw [← one_mul (rot R ^ 3),← Matrix.smul_mul,← sum_phase_matrix h a]
  simp only [Finset.sum_mul]
  refine Eq.trans ?_ e
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (rotation_summand h i j).symm

theorem rot_cube {p : Bool} (a : act R 1 = action (zeta R) p 1) :
    rot R ^ 3 = (ε * base (zeta R)^3 * (if p then zeta R else 1)) • (1 : Mat) := by
  have eq := gauss_scale h.cubic p
  have ne : gauss (zeta R) p ≠ 0 := left_ne_zero_of_mul (eq.trans_ne one_ne_zero)
  apply smul_right_injective _ ne
  dsimp only
  rw [rot_equation h a,smul_smul,mul_assoc ε,mul_left_comm,eq,mul_one]

end CatLib.IzumiXu.Classification.Double

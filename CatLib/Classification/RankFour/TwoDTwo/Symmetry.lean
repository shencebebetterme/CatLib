/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:12:22 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.FiniteOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The two transpose signs are linked by the vacuum equation

A nonzero alternating form in dimension two has full rank. Hence a
pairing whose transpose operator is involutive is either symmetric or
alternating. The four-generator equation relates the signs on the
two multiplicity spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

open scoped Matrix
namespace Matrices

private theorem skew_unit (X : Block) (n : Xᵀ ≠ X) : IsUnit (Xᵀ - X) := by
  have u : X true false - X false true ≠ 0 := by
    intro e
    apply n
    have k := sub_eq_zero.mp e
    ext i j
    cases i <;> cases j <;> first | rfl | exact k | exact k.symm
  let z := -(X true false - X false true)^2
  have nz : z ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ u)
  have d : (Xᵀ - X) * (Xᵀ - X) = z • (1 : Block) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply,z] <;> ring
  exact IsUnit.of_mul_eq_one (z⁻¹ • (Xᵀ - X)) (by
    rw [Matrix.mul_smul,d,smul_smul,inv_mul_cancel₀ nz,one_smul])

namespace Laws
variable {M : Matrices} (h : M.Laws) (nz : M.C ≠ 0)
include h nz

theorem transpose_sign (g : Bool) :
    ∃ t : ℂ, t * t = 1 ∧ (M.P g)ᵀ = t • M.P g := by
  by_cases a : (M.P g)ᵀ = M.P g
  · exact ⟨1,one_mul _,by rw [one_smul,a]⟩
  have b : M.transposeOperator g = -1 := by
    apply (skew_unit _ a).mul_right_cancel
    rw [Matrix.mul_sub,← h.pairing_transpose nz,← Matrix.mul_assoc,h.operator_involutive nz,
      one_mul,neg_one_mul,neg_sub]
  exact ⟨-1,by simp,by rw [← h.pairing_transpose nz,b,neg_one_mul,neg_one_smul]⟩

omit nz in
theorem trace_sign (g : Bool) {t : ℂ} (e : (M.P g)ᵀ = t • M.P g) :
    (M.B g * (M.P g)ᵀ * M.Q g).trace = 2 * t * M.l g * M.C := by
  rw [e,Matrix.mul_smul,smul_mul_assoc,Matrix.mul_assoc,h.BPQ,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one]
  simp only [smul_eq_mul,Fintype.card_bool,Nat.cast_ofNat]
  ring

theorem transpose_signs (nc : M.C * M.C ≠ 1) :
    ∃ t : ℂ, t * t = 1 ∧ (∀ g, (M.P g)ᵀ = (M.l g * t) • M.P g) ∧
    M.C * M.C + 4 * t * M.C = 1 := by
  obtain ⟨t,ht,a⟩ := h.transpose_sign nz false
  obtain ⟨s,hs,b⟩ := h.transpose_sign nz true
  have d := h.vacuum_equation
  rw [Fintype.sum_bool,h.trace_sign _ b,h.trace_sign _ a] at d
  change M.C * M.C + (2 * s * M.sign * M.C + 2 * t * 1 * M.C) = 1 at d
  have f : (s * M.sign - t) * (s * M.sign + t) = 0 := by
    linear_combination M.sign^2 * hs + h.sign_mul - ht
  have w : s * M.sign = t := by
    rcases mul_eq_zero.mp f with v|v
    · exact sub_eq_zero.mp v
    exact (nc (by linear_combination d - 2 * M.C * v)).elim
  have q : M.sign * t = s := by rw [← w,mul_left_comm,h.sign_mul,mul_one]
  refine ⟨t,ht,?_,?_⟩
  · rintro (_|_)
    · simpa [l] using a
    simpa [l,q] using b
  linear_combination d - 2 * M.C * w

theorem normalized_cube (g : Bool) {t : ℂ} (a : (M.P g)ᵀ = (M.l g * t) • M.P g) :
    M.B g ^ 3 = (t * M.e g) • M.H' g := by
  apply (h.units nz g).2.1.mul_right_cancel
  have r := h.rotation_cube nz g
  rw [a,smul_mul_assoc,h.H'_pairing,h.pairing_cube nz,
    smul_smul,smul_smul,mul_comm (M.e g) (M.l g),mul_assoc (M.l g) (M.e g),
    h.e_mul,mul_one,mul_assoc (M.l g) t] at r
  rw [smul_mul_assoc]
  apply smul_right_injective Block (h.l_ne g)
  dsimp only
  rw [smul_smul]
  exact r.symm

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo

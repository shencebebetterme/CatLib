/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:09:08 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Rotation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The transpose of the pairing and the vacuum equation -/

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

/-- Only the odd trivalent vertex traverses the invertible line. -/
def H' (M : Matrices) (g : Bool) : Block := if g then M.H g else 1

namespace Laws
variable {M : Matrices} (h : M.Laws)
include h

theorem turn_P (g i j k : Bool) :
    M.turn (branch g j) none none (branch g i) (branch g k) =
      M.l g * (M.H' g * M.P g) i k := by
  cases g
  · change M.P false i k = 1 * ((1 : Block) * M.P false) i k
    rw [one_mul,one_mul]
  change (∑ u, M.step (branch true j) none none u (branch true k) *
    M.slide u (branch true i)) = M.l true * (M.H true * M.P true) i k
  rw [sum_block _ true (fun u n => h.slide_support u (branch true i) (right_ne_zero_of_mul n))]
  simp only [M.step_P,Matrix.mul_apply,H,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm]

theorem rotation_transpose (g : Bool) :
    M.C • (M.B g * M.B g) = M.H' g * M.P g * (M.Q g)ᵀ := by
  ext i j
  have d := h.reduceSquare (branch g j) none none (branch g i) none none
  rw [h.sum_in] at d
  simp_rw [h.sum_out,M.step_C] at d
  have q : ∀ r, M.inside (branch g i) (branch g j) r none none ≠ 0 → out r = (g,true) := by
    intro r n
    have w : M.triple (branch g j) r none none ≠ 0 := by
      intro z
      cases g <;> simp [inside,step,branch,bit] at n z <;> simp [z] at n
    exact (h.linked_row w).symm
  rw [sum_block _ g (fun r n => q r (right_ne_zero_of_mul n))] at d
  have e : ∀ k, M.inside (branch g i) (branch g j) (branch g k) none none =
      M.l g * M.Q g j k := fun _ => M.step_Q _ _ _ _
  simp_rw [e,h.turn_P] at d
  have f : ∀ u v, M.l g * u * (M.l g * v) = u * v := by
    intro u v
    rw [mul_mul_mul_comm,h.l_mul,one_mul]
  simp_rw [f] at d
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,Finset.mul_sum]
  simpa only [Matrix.transpose_apply,B,mul_comm,mul_assoc,mul_left_comm] using d

omit h in
theorem step_B (g a b k : Bool) :
    M.step (branch g a) (branch g b) none (branch g k) none = M.B g k b := by
  cases g
  · rfl
  change M.phase (branch true b) none * M.phase (branch true k) none * _ = _
  rw [phase_right,phase_right,one_mul,one_mul]
  rfl

theorem vacuum_equation :
    M.C * M.C + (∑ g, ((M.B g * (M.P g)ᵀ * M.Q g).trace)) = 1 := by
  have d := h.reduceSquare none none none none none none
  have v : (∑ b, M.triple none none none b *
      ∑ u, M.step none b none u none * M.triple none u none none) = M.C * M.C := by
    simp only [h.vacuum_element,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [step,C]
  have w : ∀ g a, (∑ b, M.triple none none (branch g a) b *
      ∑ u, M.step (branch g a) b none u none * M.triple (branch g a) u none none) =
      ∑ j, M.P g a j * ∑ k, M.B g k j * M.Q g a k := by
    intro g a
    rw [sum_block _ g (fun r n => (h.linked_col (left_ne_zero_of_mul n)).symm)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [sum_block _ g (fun r n => (h.linked_row (right_ne_zero_of_mul n)).symm)]
    simp_rw [step_B]
    rfl
  rw [Fintype.sum_option,v,Fintype.sum_prod_type] at d
  simp only [branch] at w
  simp_rw [w] at d
  have e : (∑ l, M.turn none none none none l * M.inside none none l none none) = 1 := by
    simp [turn,inside]
  rw [e] at d
  rw [← d]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_assoc]

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo

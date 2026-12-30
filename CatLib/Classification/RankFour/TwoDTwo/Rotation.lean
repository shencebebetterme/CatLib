/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:08:26 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Slide

/-! # Two inverse-pairing identities from the four-generator overlap -/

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

def e (M : Matrices) (g : Bool) : ℂ := if g then M.η else 1

variable (M : Matrices)

theorem step_Q (g i j a : Bool) :
    M.step (branch g a) (branch g i) (branch g j) none none = M.l g * M.Q g i j := by
  cases g
  · exact (one_mul _).symm
  change (M.l true * 1) * M.Q true i j = _
  rw [mul_one]

theorem step_P (g i j a : Bool) :
    M.step (branch g a) none none (branch g i) (branch g j) = M.l g * M.P g i j := by
  cases g
  · exact (one_mul _).symm
  change (1 * M.l true) * M.P true i j = _
  rw [one_mul]

theorem step_C (g a : Bool) :
    M.step (branch g a) none none none none = M.C := by
  cases g
  · rfl
  change 1 * 1 * M.C = M.C
  rw [one_mul,one_mul]

namespace Laws
variable {M} (h : M.Laws)
include h

theorem sum_in (g i : Bool) (f : Slot → Slot → ℂ) :
    (∑ a, ∑ b, M.triple (branch g i) none a b * f a b) =
      ∑ j, M.B g j i * f (branch g j) none := by
  have d : ∀ a, (∑ b, M.triple (branch g i) none a b * f a b) =
      M.triple (branch g i) none a none * f a none := by
    intro a
    rw [Finset.sum_eq_single none]
    · intro b _ n
      by_contra q
      exact n (h.linked_in (left_ne_zero_of_mul q)).2
    simp
  simp_rw [d]
  exact sum_block _ g (fun a n => (h.linked_in (left_ne_zero_of_mul n)).1)

theorem sum_out (g i : Bool) (a : Slot) (f : Slot → ℂ) :
    (∑ u, f u * M.triple a u (branch g i) none) = f none * M.triple a none (branch g i) none := by
  rw [Finset.sum_eq_single none]
  · intro u _ n
    by_contra q
    exact n (h.linked_out (right_ne_zero_of_mul q)).2
  simp

/-- The rotation and both pairings are invertible as soon as the
vacuum coefficient is nonzero. -/
theorem rotation_PQ (g : Bool) :
    M.l g • (M.B g * (M.P g * M.Q g)) = M.C • (1 : Block) := by
  ext i j
  have d := h.reduceSquare none none (branch g j) (branch g i) none none
  simp_rw [h.sum_out] at d
  rw [sum_block _ g] at d
  · have m : ∀ a : Bool, (∑ b, M.triple none none (branch g a) b *
        (M.step (branch g a) b (branch g j) none none * M.B g i a)) =
        ∑ k, M.P g a k * (M.l g * M.Q g k j * M.B g i a) := by
      intro a
      rw [sum_block _ g (fun r n => (h.linked_col (left_ne_zero_of_mul n)).symm)]
      simp_rw [M.step_Q]
      rfl
    change (∑ a : Bool, ∑ b, M.triple none none (branch g a) b *
      (M.step (branch g a) b (branch g j) none none * M.B g i a)) = _ at d
    simp_rw [m] at d
    have q : M.inside (branch g i) none none none none = M.C := M.step_C _ _
    simp only [turn,Option.isSome_none,Bool.false_eq_true,ite_false,true_and,
      ite_mul,ite_and,zero_mul,one_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,q] at d
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.one_apply,mul_ite,
      mul_one,mul_zero]
    simpa only [branch,Option.some.injEq,Prod.mk.injEq,true_and,eq_comm,Finset.mul_sum,
      mul_comm,mul_assoc,mul_left_comm] using d
  intro a n
  obtain ⟨b,_,nb⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  exact (h.linked_out (right_ne_zero_of_mul (right_ne_zero_of_mul nb))).1

theorem turn_C (g j : Bool) :
    M.turn (branch g j) none none none none = M.e g * M.C := by
  cases g
  · exact (one_mul _).symm
  change (∑ u, M.step (branch true j) none none u none * M.slide u none) = M.η * M.C
  simp only [h.slide_none_right,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,M.step_C]
  exact mul_comm _ _

theorem rotation_QP (g : Bool) :
    M.l g • ((M.B g)ᵀ * (M.Q g * M.P g)) = (M.e g * M.C) • (1 : Block) := by
  ext j i
  have d := h.reduceSquare (branch g j) none none none none (branch g i)
  rw [h.sum_in] at d
  have m : ∀ a : Bool, (∑ u, M.step (branch g a) none none u (branch g i) *
      M.triple (branch g a) u none none) = ∑ k, M.l g * M.P g k i * M.Q g a k := by
    intro a
    rw [sum_block _ g (fun r n => (h.linked_row (right_ne_zero_of_mul n)).symm)]
    simp_rw [M.step_P]
    rfl
  simp_rw [m] at d
  simp only [inside,Option.isSome_none,Bool.false_eq_true,ite_false,true_and,
    mul_ite,ite_and,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,h.turn_C] at d
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply,mul_ite,mul_zero,mul_one]
  simpa only [branch,Option.some.injEq,Prod.mk.injEq,true_and,Finset.mul_sum,
    mul_comm,mul_assoc,mul_left_comm] using d

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo

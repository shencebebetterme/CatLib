/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:07:12 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.VacuumSlots

/-! # Rotation and pairing under the slide -/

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

@[simp] theorem go_branch (M : Matrices) (g i : Bool) (s t : Slot) :
    M.go (branch g i) s t = M.slide s t := rfl
@[simp] theorem phase_branch (M : Matrices) (g i j : Bool) :
    M.phase (branch g i) (branch g j) = M.l g := by cases g <;> rfl
@[simp] theorem phase_left (M : Matrices) (s : Slot) : M.phase none s = 1 := rfl
@[simp] theorem phase_right (M : Matrices) (s : Slot) : M.phase s none = 1 := by
  simp [phase,bit]

namespace Laws
variable {M : Matrices} (h : M.Laws)
include h

theorem eta_ne : M.η ≠ 0 := left_ne_zero_of_mul (h.eta_mul ▸ one_ne_zero)

theorem slide_rotation (g : Bool) :
    M.B g * M.H g = M.H g * M.B g := by
  ext i j
  have e := h.reducePass (branch g j) none (branch g i) none
  rw [sum_block _ g (fun r n => (h.slide_support (branch g j) r (left_ne_zero_of_mul n)).symm)] at e
  simp only [go_branch,h.slide_none_left,h.slide_none_right,phase_right,
    one_mul,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at e
  rw [sum_block _ g (fun r n => h.slide_support r (branch g i) (right_ne_zero_of_mul n))] at e
  apply mul_right_cancel₀ h.eta_ne
  simpa only [Matrix.mul_apply,B,H,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm] using e

theorem slide_pairing (g : Bool) :
    M.η • M.P g = M.l g • (M.H g * M.P g * (M.H g)ᵀ) := by
  ext i j
  have e := h.reducePass none none (branch g i) (branch g j)
  simp only [h.slide_none_left,go_branch,phase_left,one_mul,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  rw [sum_block _ g (fun r n => h.slide_support r (branch g j) (right_ne_zero_of_mul n))] at e
  have step : ∀ l, (∑ u, M.phase u l * M.triple none none u l * M.slide u (branch g i)) =
      ∑ v, M.phase (branch g v) l * M.triple none none (branch g v) l * M.slide (branch g v) (branch g i) :=
    fun l => sum_block _ g (fun r n => h.slide_support r (branch g i) (right_ne_zero_of_mul n))
  simp only [step,phase_branch,go,Option.isSome_none,Bool.false_eq_true,ite_false,true_and,
    ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,P,H]
  simpa only [Finset.sum_mul,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm] using e

theorem slide_pairing_right (g : Bool) :
    M.H g * M.P g = M.η • (M.P g * (M.H g)ᵀ) := by
  have e := congrArg (· * (M.H g)ᵀ) (h.slide_pairing g)
  rw [smul_mul_assoc,smul_mul_assoc,Matrix.mul_assoc _ (M.H g)ᵀ,
    ← Matrix.transpose_mul,h.slide_involution,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,h.l_mul,one_smul] at e
  exact e.symm

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo

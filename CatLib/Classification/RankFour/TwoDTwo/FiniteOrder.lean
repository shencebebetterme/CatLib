/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:11:20 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Nondegenerate

/-! # Finite order of the rotation

The transpose of the bilinear form is obtained by composing with
an involution. Its square determines the sixth power of the rotation,
without a positive Hermitian form or a choice of eigenvectors.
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

/-- The operator comparing the pairing with its transpose. -/
def transposeOperator (M : Matrices) (g : Bool) := M.e g • (M.B g ^ 3 * M.H' g)

namespace Laws
variable {M : Matrices} (h : M.Laws)
include h

theorem H'_square (g : Bool) : M.H' g * M.H' g = M.l g • (1 : Block) := by
  cases g
  · change (1 : Block) * 1 = (1 : ℂ) • (1 : Block)
    rw [one_mul,one_smul]
  exact h.slide_involution _

theorem H'_commutes (g : Bool) : Commute (M.H' g) (M.B g ^ 3) := by
  apply Commute.pow_right
  cases g
  · exact Commute.one_left _
  exact (h.slide_rotation true).symm

theorem H'_pairing (g : Bool) : M.P g * (M.H' g)ᵀ = M.e g • (M.H' g * M.P g) := by
  cases g
  · simp [H',e]
  change M.P true * (M.H true)ᵀ = M.η • (M.H true * M.P true)
  rw [h.slide_pairing_right,smul_smul,h.eta_mul,one_smul]

variable (nz : M.C ≠ 0)
include nz

theorem pairing_cube (g : Bool) :
    M.P g * (M.B g)ᵀ ^ 3 = M.e g • (M.B g ^ 3 * M.P g) := by
  simp only [pow_succ,pow_zero,one_mul,← Matrix.mul_assoc]
  rw [h.pairing_rotation nz,smul_mul_assoc,Matrix.mul_assoc,h.pairing_rotation nz,
    Matrix.mul_smul,smul_smul,h.e_mul,one_smul,Matrix.mul_assoc,Matrix.mul_assoc,
    h.pairing_rotation nz,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem pairing_transpose (g : Bool) :
    M.transposeOperator g * M.P g = (M.P g)ᵀ := by
  have d := h.rotation_cube nz g
  rw [h.pairing_cube nz,smul_smul,mul_comm (M.e g) (M.l g),mul_assoc,
    h.e_mul,mul_one] at d
  have f := congrArg (· * (M.H' g)ᵀ) d
  rw [Matrix.mul_assoc,← Matrix.transpose_mul,h.H'_square,Matrix.transpose_smul,
    Matrix.transpose_one,Matrix.mul_smul,Matrix.mul_one,smul_mul_assoc,Matrix.mul_assoc,
    h.H'_pairing,Matrix.mul_smul] at f
  unfold transposeOperator
  rw [smul_mul_assoc,Matrix.mul_assoc]
  exact ((smul_right_injective Block (h.l_ne g)) f).symm

theorem operator_pairing (g : Bool) :
    M.P g * (M.transposeOperator g)ᵀ = M.transposeOperator g * M.P g := by
  unfold transposeOperator
  rw [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_pow,Matrix.mul_smul,
    ← Matrix.mul_assoc,h.H'_pairing,smul_mul_assoc,Matrix.mul_assoc,h.pairing_cube nz,
    Matrix.mul_smul,smul_smul (M.e g) (M.e g),h.e_mul,one_smul,← Matrix.mul_assoc,
    (h.H'_commutes g).eq,smul_mul_assoc]

theorem operator_involutive (g : Bool) :
    M.transposeOperator g * M.transposeOperator g = 1 := by
  apply (h.units nz g).2.1.mul_right_cancel
  have d := congrArg Matrix.transpose (h.pairing_transpose nz g)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,← h.pairing_transpose nz,
    Matrix.mul_assoc,h.operator_pairing nz] at d
  rw [one_mul,Matrix.mul_assoc]
  exact d

theorem sixth_power (g : Bool) : M.B g ^ 6 = M.l g • (1 : Block) := by
  have d := h.operator_involutive nz g
  unfold transposeOperator at d
  rw [smul_mul_assoc,Matrix.mul_smul,smul_smul,h.e_mul,one_smul,
    Matrix.mul_assoc,← Matrix.mul_assoc (M.H' g),(h.H'_commutes g).eq,Matrix.mul_assoc _ (M.H' g),
    h.H'_square,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,← pow_add] at d
  change M.l g • (M.B g ^ 6) = 1 at d
  rw [← d,smul_smul,h.l_mul,one_smul]

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo

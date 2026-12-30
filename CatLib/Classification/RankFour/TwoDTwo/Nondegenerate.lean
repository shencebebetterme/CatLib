/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:10:36 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Pairing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Module.Torsion.Field

/-! # Nondegeneracy and the transpose of the rotation

The two vacuum equations give a right inverse and a left inverse.
All arguments are bilinear over the ground field.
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

private theorem inverse_pair {X Y : Block} {z : ℂ} (nz : z ≠ 0)
    (h : X * Y = z • (1 : Block)) :
    IsUnit X ∧ IsUnit Y ∧ Y * X = z • (1 : Block) := by
  have u : X * (z⁻¹ • Y) = 1 := by
    rw [Matrix.mul_smul,h,smul_smul,inv_mul_cancel₀ nz,one_smul]
  have v : Y * (z⁻¹ • X) = 1 := by
    rw [Matrix.mul_smul,← smul_mul_assoc]
    exact mul_eq_one_comm.mp u
  refine ⟨IsUnit.of_mul_eq_one _ u,IsUnit.of_mul_eq_one _ v,?_⟩
  rw [Matrix.mul_smul] at v
  rw [← v,smul_smul,mul_inv_cancel₀ nz,one_smul]

namespace Laws
variable {M : Matrices} (h : M.Laws)
include h

theorem e_mul (g : Bool) : M.e g * M.e g = 1 := by
  cases g
  · exact one_mul _
  exact h.eta_mul

theorem l_ne (g : Bool) : M.l g ≠ 0 :=
  left_ne_zero_of_mul (h.l_mul g ▸ one_ne_zero)

theorem e_ne (g : Bool) : M.e g ≠ 0 :=
  left_ne_zero_of_mul (h.e_mul g ▸ one_ne_zero)

theorem BPQ (g : Bool) :
    M.B g * (M.P g * M.Q g) = (M.l g * M.C) • (1 : Block) := by
  have e := congrArg (M.l g • ·) (h.rotation_PQ g)
  rw [smul_smul,h.l_mul,one_smul,smul_smul] at e
  exact e

theorem BtQP (g : Bool) :
    (M.B g)ᵀ * (M.Q g * M.P g) = (M.e g * (M.l g * M.C)) • (1 : Block) := by
  have e := congrArg (M.l g • ·) (h.rotation_QP g)
  rw [smul_smul,h.l_mul,one_smul,smul_smul,mul_left_comm] at e
  exact e

variable (nz : M.C ≠ 0)
include nz

theorem units (g : Bool) : IsUnit (M.B g) ∧ IsUnit (M.P g) ∧ IsUnit (M.Q g) := by
  have d := mul_ne_zero (h.l_ne g) nz
  have a := inverse_pair d (h.BPQ g)
  have b := inverse_pair (X := M.B g * M.P g) (Y := M.Q g) d (by rw [mul_assoc,h.BPQ])
  exact ⟨a.1,(inverse_pair (X := M.P g) (Y := M.Q g * M.B g) d
    (by rw [← mul_assoc,a.2.2])).1,b.2.1⟩

theorem PBtQ (g : Bool) :
    M.P g * (M.B g)ᵀ * M.Q g = (M.e g * (M.l g * M.C)) • (1 : Block) :=
  (mul_assoc _ _ _).trans (inverse_pair (X := (M.B g)ᵀ * M.Q g) (Y := M.P g) (mul_ne_zero (h.e_ne g)
      (mul_ne_zero (h.l_ne g) nz)) (by rw [mul_assoc,h.BtQP] )).2.2

theorem pairing_rotation (g : Bool) :
    M.P g * (M.B g)ᵀ = M.e g • (M.B g * M.P g) := by
  apply (h.units nz g).2.2.mul_right_cancel
  rw [h.PBtQ nz,smul_mul_assoc,Matrix.mul_assoc,h.BPQ,smul_smul]

theorem rotation_cube (g : Bool) :
    (M.P g)ᵀ * (M.H' g)ᵀ =
      (M.e g * M.l g) • (M.P g * (M.B g)ᵀ ^ 3) := by
  have d := congrArg Matrix.transpose (h.rotation_transpose g)
  rw [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_mul] at d
  have e := congrArg ((M.P g * (M.B g)ᵀ) * ·) d
  rw [Matrix.mul_smul,← Matrix.mul_assoc _ (M.Q g),h.PBtQ nz,smul_mul_assoc,one_mul,
    Matrix.mul_assoc,← pow_two,← pow_succ',← mul_assoc] at e
  have f := (smul_right_injective Block nz) (show M.C • (M.P g * (M.B g)ᵀ ^ 3) =
      M.C • ((M.e g * M.l g) • ((M.P g)ᵀ * (M.H' g)ᵀ)) from by
    rw [smul_smul,mul_comm M.C]
    exact e)
  rw [f,smul_smul,mul_mul_mul_comm,h.e_mul,h.l_mul,one_mul,one_smul]

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo

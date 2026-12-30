/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:35:26 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Symmetry
public import CatLib.LinearAlgebra.FiniteOrderBlocks
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The two commuting finite-order operators on each multiplicity space -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open Matrix
open scoped Matrix
set_option backward.isDefEq.respectTransparency false

variable {M : Matrices} {t : ℂ}

theorem Laws.diagonalize (h : M.Laws) (nz : M.C ≠ 0) (g : Bool) :
    ∃ U : Blockˣ, (U.val * M.H g * (U⁻¹).val).IsDiag ∧
      (U.val * M.B g * (U⁻¹).val).IsDiag := by
  have a : M.H g ^ 4 = 1 := by
    rw [show 4 = 2 + 2 from rfl,pow_add,pow_two,h.slide_involution,Matrix.smul_mul,
      Matrix.one_mul,smul_smul,h.l_mul,one_smul]
  have b : M.B g ^ 12 = 1 := by
    rw [show 12 = 6 + 6 from rfl,pow_add,h.sixth_power nz,Matrix.smul_mul,
      Matrix.one_mul,smul_smul,h.l_mul,one_smul]
  exact periodic_pair_diagonalize a b (h.slide_rotation g).symm

/-- Simultaneous eigenbases, with the common sign determined by the
vacuum equation. -/
structure Spectral (M : Matrices) (t : ℂ) : Prop where
  laws : M.Laws
  nz : M.C ≠ 0
  square : t * t = 1
  symm : ∀ g, (M.P g)ᵀ = (M.l g * t) • M.P g
  vacuum : M.C * M.C + 4 * t * M.C = 1
  diagonalH : ∀ g, (M.H g).IsDiag
  diagonalB : ∀ g, (M.B g).IsDiag

namespace Spectral

variable (s : M.Spectral t)
include s

theorem P_unit (g : Bool) : IsUnit (M.P g) := (s.laws.units s.nz g).2.1

theorem H_square (g i : Bool) : M.H g i i * M.H g i i = M.l g := by
  have r := congrFun (congrFun (s.laws.slide_involution g) i) i
  rw [← (s.diagonalH g).diagonal_diag,diagonal_mul,diagonal_apply_eq,
    Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at r
  exact r

theorem H_ne (g i : Bool) : M.H g i i ≠ 0 :=
  left_ne_zero_of_mul (by rw [s.H_square]; exact s.laws.l_ne g)

theorem B_cube (g i : Bool) :
    M.B g i i ^ 3 = (t * M.e g) * (if g then M.H g i i else 1) := by
  have r := congrFun (congrFun (s.laws.normalized_cube s.nz g (s.symm g)) i) i
  rw [← (s.diagonalB g).diagonal_diag,diagonal_pow,diagonal_apply_eq,Pi.pow_apply,
    Matrix.smul_apply,smul_eq_mul] at r
  cases g <;> simpa [H'] using r

theorem H_link (g i j : Bool) (p : M.P g i j ≠ 0) :
    M.H g i i = M.η * M.H g j j := by
  have r := congrFun (congrFun (s.laws.slide_pairing_right g) i) j
  rw [← (s.diagonalH g).diagonal_diag,diagonal_mul,Matrix.smul_apply,diagonal_transpose,mul_diagonal,
    smul_eq_mul,mul_comm (M.P g i j),← _root_.mul_assoc] at r
  exact mul_right_cancel₀ p r

theorem B_link (g i j : Bool) (p : M.P g i j ≠ 0) :
    M.B g j j = M.e g * M.B g i i := by
  have r := congrFun (congrFun (s.laws.pairing_rotation s.nz g) i) j
  rw [← (s.diagonalB g).diagonal_diag,diagonal_transpose,mul_diagonal,Matrix.smul_apply,
    diagonal_mul,smul_eq_mul,mul_comm (M.P g i j),← _root_.mul_assoc] at r
  exact mul_right_cancel₀ p r

theorem P_flip (g i j : Bool) : M.P g j i = (M.l g * t) * M.P g i j :=
  congrFun (congrFun (s.symm g) i) j

end Spectral
end CatLib.RankFour.TwoDTwo.Matrices

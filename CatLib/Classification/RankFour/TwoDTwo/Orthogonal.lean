/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:38:24 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Diagonal
public import CatLib.LinearAlgebra.DiagonalCongruence

/-! # Normalizing the trivalent pairing without changing the spectrum

A pair of different eigencharacters has orthogonal eigenlines when the
pairing is symmetric and the slide is self-adjoint. If both operators are
scalar, any congruence is allowed. In every other case the pairing exchanges
the two lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


private theorem scalar_conj {A : Block} (d : A.IsDiag) (eq : A false false = A true true)
    (X : Blockˣ) : X.val * A * (X⁻¹).val = A := by
  have a : A = A false false • (1 : Block) := by
    refine d.diagonal_diag.symm.trans ?_
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul]
    congr 1
    funext i
    cases i <;> simp
    exact eq.symm
  calc
    _ = X.val * (A false false • (1 : Block)) * (X⁻¹).val :=
      congrArg (fun P => X.val * P * (X⁻¹).val) a
    _ = A := by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Units.mul_inv]; exact a.symm

/-- Symmetric, self-adjoint case. -/
def orthogonal (M : Matrices) (t : ℂ) (g : Bool) : Prop :=
  M.η = 1 ∧ M.l g * t = 1

namespace Spectral
variable (s : M.Spectral t)
include s

theorem orthogonal_basis (g : Bool) (a : M.orthogonal t g) :
    ∃ X : Blockˣ, X.val * M.H g * (X⁻¹).val = M.H g ∧
      X.val * M.B g * (X⁻¹).val = M.B g ∧ X.val * M.P g * X.valᵀ = 1 := by
  have sym : (M.P g).IsSymm := (s.symm g).trans (by rw [a.2,one_smul])
  by_cases d : (M.P g).IsDiag
  · obtain ⟨x,k⟩ := diagonal_congruence (s.P_unit g) d
    exact ⟨diagonalUnits x,diagonalUnits_conj _ (s.diagonalH g),diagonalUnits_conj _ (s.diagonalB g),k⟩
  have p : M.P g false true ≠ 0 := by
    intro n
    have q := s.P_flip g false true
    rw [n,mul_zero] at q
    exact d (by rintro (_|_) (_|_) h <;> first | exact (h rfl).elim | exact n | exact q)
  obtain ⟨X,hX⟩ := symmetric_congruence (s.P_unit g) sym
  have h := s.H_link g false true p
  rw [a.1,one_mul] at h
  have k := s.B_link g false true p
  have v : M.e g = 1 := by simp [e,a.1]
  rw [v,one_mul] at k
  exact ⟨X,scalar_conj (s.diagonalH g) h X,scalar_conj (s.diagonalB g) k.symm X,hX⟩

theorem zero_diagonal (g : Bool) (a : ¬M.orthogonal t g) (i : Bool) : M.P g i i = 0 := by
  by_contra n
  apply a
  constructor
  · apply mul_right_cancel₀ (s.H_ne g i)
    rw [one_mul]
    exact (s.H_link g i i n).symm
  apply mul_right_cancel₀ n
  rw [one_mul]
  exact (s.P_flip g i i).symm

theorem off_diagonal (g : Bool) (a : ¬M.orthogonal t g) : M.P g false true ≠ 0 := by
  intro n
  have z : M.P g = 0 := by
    have w := s.P_flip g false true
    rw [n,mul_zero] at w
    ext i j
    cases i <;> cases j <;> first | exact s.zero_diagonal g a _ | exact n | exact w
  exact (s.P_unit g).ne_zero z

end Spectral
end CatLib.RankFour.TwoDTwo.Matrices

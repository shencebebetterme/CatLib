/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:18:36 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Congruence

/-! # Changing the order and the grouping of orthogonal summands -/

@[expose] public section
namespace Matrix.Congruent
open Matrix
variable {R ι κ μ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype μ] [DecidableEq μ]

local notation:80 A " ⊞ " B:80 => Matrix.fromBlocks A 0 0 B

/-- Associate an orthogonal sum by reindexing. -/
theorem blocks_assoc (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix μ μ R) :
    Congruent ((A ⊞ B) ⊞ C) (A ⊞ B ⊞ C) := by
  have h := Congruent.of_equiv (A ⊞ B ⊞ C) (Equiv.sumAssoc ι κ μ)
  have e : (A ⊞ B ⊞ C).submatrix (Equiv.sumAssoc ι κ μ) (Equiv.sumAssoc ι κ μ) =
      (A ⊞ B) ⊞ C := by
    ext ((i|i)|i) ((j|j)|j) <;> rfl
  rw [e] at h
  exact h.symm

/-- Interchange the last two summands. -/
theorem blocks_swap (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix μ μ R) :
    Congruent ((A ⊞ B) ⊞ C) ((A ⊞ C) ⊞ B) := by
  have h := Congruent.of_equiv (B ⊞ C) (Equiv.sumComm μ κ)
  have e : (B ⊞ C).submatrix (Equiv.sumComm μ κ) (Equiv.sumComm μ κ) = C ⊞ B := by
    ext (i|i) (j|j) <;> rfl
  rw [e] at h
  exact ((blocks_assoc A B C).trans ((Congruent.refl A).fromBlocks h)).trans
    (blocks_assoc A C B).symm

/-- Relabel an auxiliary diagonal matrix using an arbitrary equivalent index type. -/
theorem diagonal_equiv (a : ι → R) (e : κ ≃ ι) :
    Congruent (diagonal a) (diagonal (a ∘ e)) := by
  simpa only [submatrix_diagonal_equiv] using Congruent.of_equiv (diagonal a) e

end Matrix.Congruent

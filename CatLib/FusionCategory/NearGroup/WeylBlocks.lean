/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:21:50 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.WeylBasis
public import CatLib.FusionCategory.NearGroup.MatrixBlocks

/-! # Diagonal and shift actions on the blocks of a matrix -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
local notation "L" => S.left R
local notation "T" => S.middle R
local notation "β" => S.gXg R

variable {D : Type} {coord : G × D ≃ M} {S R} (h : S.WeylForm R coord)
include h

theorem WeylForm.mul_left_block (A : Matrix M M ℂ) (a i j : G) :
    block coord (L a * A) i j = β a (-i) • block coord A i j := by
  ext d e
  rw [h.left,block_apply,diagonal_mul]
  simp only [Equiv.symm_apply_apply]
  rfl

theorem WeylForm.block_mul_left (A : Matrix M M ℂ) (a i j : G) :
    block coord (A * L a) i j = β a (-j) • block coord A i j := by
  ext d e
  rw [h.left,block_apply,mul_diagonal,mul_comm]
  simp only [Equiv.symm_apply_apply]
  rfl

theorem WeylForm.mul_middle_block (A : Matrix M M ℂ) (a i j : G) :
    block coord (T a * A) i j = block coord A (i-a) j := by
  ext d e
  rw [h.middle,block_apply,mul_apply]
  simp [shift,block]

theorem WeylForm.block_mul_middle_transpose (A : Matrix M M ℂ) (a i j : G) :
    block coord (A * (T a)ᵀ) i j = block coord A i (j-a) := by
  ext d e
  rw [h.middle,block_apply,mul_apply]
  simp [shift,block]

theorem WeylForm.middle_transpose (a : G) : (T a)ᵀ = T (-a) := by
  ext i j
  obtain ⟨⟨i,d⟩,rfl⟩ := coord.surjective i
  obtain ⟨⟨j,e⟩,rfl⟩ := coord.surjective j
  simp [h.middle,shift,eq_sub_iff_add_eq,eq_comm]

theorem WeylForm.block_mul_middle (A : Matrix M M ℂ) (a i j : G) :
    block coord (A * T a) i j = block coord A i (j+a) := by
  simpa only [h.middle_transpose,neg_neg,sub_neg_eq_add] using
    h.block_mul_middle_transpose A (-a) i j

theorem WeylForm.left_transpose (a : G) : (L a)ᵀ = L a := by
  rw [h.left,diagonal_transpose]

theorem WeylForm.phase_ext {a b : G} (t : ∀ g, β g a = β g b) : a = b := by
  apply sub_eq_zero.mp
  apply h.separates
  intro c
  rw [h.symmetric,sub_eq_add_neg,h.gXg_add',t,← h.gXg_add',add_neg_cancel,S.gXg_zero']

end CatLib.FusionMultiplicity.NearGroup

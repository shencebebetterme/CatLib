/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:22:46 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.WeylBlocks

/-! # The residual projective action on the multiplicity of a character -/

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
variable {D : Type} (coord : G × D ≃ M)

/-- The residual projective action on the copies of each character. -/
def phaseAction (a : G) := block coord (S.right R a) a 0

/-- The pairing and rotation at the trivial character. -/
def pairingForm := block coord (S.cap R 0) 0 0
def baseRotation := block coord (S.rotation R 0) 0 0

local notation "β" => S.gXg R
local notation "A" => S.phaseAction R coord
local notation "J" => S.rotation R 0
local notation "W" => S.cap R 0
local notation "J₀" => S.baseRotation R coord
local notation "W₀" => S.pairingForm R coord

variable {S R coord} (h : S.WeylForm R coord)
include h

theorem WeylForm.right_support (a i j : G) (ne : block coord (S.right R a) i j ≠ 0) :
    i = j + a := by
  have e : a + -i = -j := by
    apply h.phase_ext
    intro g
    have q := congrArg (fun H => block coord H i j) (S.left_right R g a)
    rw [block_smul,h.mul_left_block,h.block_mul_left,smul_smul,← h.gXg_add'] at q
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,q,sub_self] :
      (β g (a + -i) - β g (-j)) • block coord (S.right R a) i j = 0)).resolve_right ne)
  calc
    i = -(a + -i) + a := by abel
    _ = _ := by rw [e,neg_neg]

theorem WeylForm.right_block' (a j : G) :
    block coord (S.right R a) (j+a) j = β j a • A a := by
  have q := congrArg (fun H => block coord H (j+a) 0) (S.middle_right R j a)
  rw [block_smul,h.mul_middle_block,h.block_mul_middle,add_sub_cancel_left,zero_add] at q
  exact q.symm

theorem WeylForm.right_block [DecidableEq G] (a i j : G) :
    block coord (S.right R a) i j = if i = j+a then β j a • A a else 0 := by
  split
  · rename_i e
    rw [e,h.right_block']
  · rename_i ne
    exact by_contra (fun nz => ne (h.right_support a i j nz))

omit h in
theorem phaseAction_zero [DecidableEq D] : A 0 = 1 := by
  rw [phaseAction,S.right_zero,block_one,ite_eq_left rfl]

variable [Fintype G] [Fintype D]

theorem WeylForm.block_mul_right (H : Matrix M M ℂ) (a i j : G) :
    block coord (H * S.right R a) i j =
      block coord H i (j+a) * (β j a • A a) := by
  rw [block_mul]
  simp [h.right_block]

theorem WeylForm.right_addition (a b : G) : A (a+b) = β b a • (A a * A b) := by
  unfold phaseAction
  rw [h.right_add,h.block_mul_right,zero_add,S.gXg_zero,one_smul,add_comm a b,h.right_block',
    Matrix.smul_mul]
  rfl

theorem WeylForm.mul_right_block (H : Matrix M M ℂ) (a i j : G) :
    block coord (S.right R a * H) i j =
      (β (i-a) a • A a) * block coord H (i-a) j := by
  rw [block_mul]
  simp [h.right_block,← sub_eq_iff_eq_add]

variable [DecidableEq D]

theorem WeylForm.phaseAction_unit (a : G) : IsUnit (A a) := by
  have eq := h.right_addition a (-a)
  rw [add_neg_cancel,phaseAction_zero,← Matrix.mul_smul] at eq
  exact IsUnit.of_mul_eq_one _ eq.symm

theorem WeylForm.phaseAction_inv (a : G) :
    (A a)⁻¹ = β (-a) a • A (-a) := by
  have eq := h.right_addition a (-a)
  rw [add_neg_cancel,phaseAction_zero,← Matrix.mul_smul] at eq
  exact Matrix.inv_eq_right_inv eq.symm

omit [DecidableEq D] in
theorem WeylForm.phaseAction_comm (a b : G) : A a * A b = A b * A a := by
  have eq := h.right_addition b a
  rw [add_comm,h.right_addition,h.symmetric b a] at eq
  exact smul_right_injective _ (S.gXg_ne R a b) eq

end CatLib.FusionMultiplicity.NearGroup

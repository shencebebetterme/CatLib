/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:24:08 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.RightAction

/-! # Fourier blocks of the pairing and copairing -/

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

def cupForm := block coord (S.cup R 0) 0 0

local notation "V₀" => S.cupForm R coord
local notation "V" => S.cup R 0
local notation "β" => S.gXg R
local notation "A" => S.phaseAction R coord
local notation "J" => S.rotation R 0
local notation "W" => S.cap R 0
local notation "J₀" => S.baseRotation R coord
local notation "W₀" => S.pairingForm R coord

variable {S R coord} (h : S.WeylForm R coord)
include h

theorem WeylForm.cap_support (i j : G) (ne : block coord W i j ≠ 0) : i + j = 0 := by
  have w : -j + -i = 0 := by
    apply h.phase_ext
    intro g
    have q := congrArg (fun H => block coord H i j) (S.left_cap (R := R) g)
    rw [h.left_transpose,h.block_mul_left,h.mul_left_block,smul_smul,← h.gXg_add'] at q
    rw [S.gXg_zero']
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,q,one_smul,sub_self] :
      (β g (-j + -i) - 1) • block coord W i j = 0)).resolve_right ne)
  calc
    i+j = -(-j + -i) := by abel
    _ = 0 := by rw [w,neg_zero]

theorem WeylForm.cap_translate (a i j : G) :
    block coord (S.cap R a) i j = block coord W (i+a) j := by
  have e := congrArg (fun H => block coord H (i+a) j) (h.middle_cap a)
  rw [h.mul_middle_block,add_sub_cancel_right] at e
  exact e

theorem WeylForm.cup_translate (a i j : G) :
    block coord (S.cup R a) i j = block coord V (i-a) j := by
  have e := congrArg (fun H => block coord H (i-a) j) (h.middle_cup a)
  rw [h.middle_transpose,h.mul_middle_block,sub_neg_eq_add,sub_add_cancel] at e
  exact e

variable (vac : S.cross R 0 0 ≠ 0)
include vac

theorem WeylForm.cup_twist (a : G) :
    (S.left R a)ᵀ * V = V * S.middle R a := by
  ext i j
  have eq := R.pentagon_at X (ℓ a) X X X X (ℓ 0) X X u u u i u j X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_gx,S.sum_xxx,S.sum_xxg] at eq
  change (∑ v, S.XgX R a 0 * V v j * S.left R a v i) =
    ∑ g, V i g * S.middle R a g j at eq
  simpa only [h.mixed vac,S.gXg_zero,one_mul,Matrix.mul_apply,Matrix.transpose_apply,mul_comm (V _ j)] using eq

theorem WeylForm.cup_block (a i j : G) :
    block coord (S.cup R a) i j = β (i-a) (-j) • V₀ := by
  have e := congrArg (fun H => block coord H 0 0) (h.cup_twist vac j)
  rw [h.left_transpose,h.mul_left_block,h.block_mul_middle,zero_add,
    neg_zero,S.gXg_zero',one_smul] at e
  rw [h.cup_translate,← h.cup_left (i-a),h.block_mul_left,
    h.cup_translate,sub_self,← e]
  rfl

variable [Fintype G] [Fintype D]

theorem WeylForm.cap_reduced (i : G) : block coord W i (-i) = A i * W₀ := by
  have e := congrArg (fun H => block coord H i 0) (h.right_cap vac i)
  rw [h.mul_right_block,sub_self,S.gXg_zero,one_smul,h.block_mul_middle_transpose,
    zero_sub] at e
  exact e.symm

theorem WeylForm.cap_block [DecidableEq G] (a i j : G) :
    block coord (S.cap R a) i j = if i + a + j = 0 then A (i+a) * W₀ else 0 := by
  rw [h.cap_translate]
  split
  · rename_i e
    rw [show j = -(i+a) from eq_neg_of_add_eq_zero_right e,h.cap_reduced vac]
  · rename_i ne
    exact by_contra fun nz => ne (h.cap_support _ _ nz)

end CatLib.FusionMultiplicity.NearGroup

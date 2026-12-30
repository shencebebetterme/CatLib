/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:25:52 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.PairingBlocks
public import CatLib.FusionCategory.NearGroup.RotationBlocks

/-! # Reduced pairing, rotation and their nondegeneracy -/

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

local notation "β" => S.gXg R
local notation "A" => S.phaseAction R coord
local notation "J" => S.rotation R 0
local notation "W" => S.cap R 0
local notation "J₀" => S.baseRotation R coord
local notation "W₀" => S.pairingForm R coord

variable {S R coord} (h : S.WeylForm R coord)
include h

local notation "V" => S.cup R 0
local notation "V₀" => S.cupForm R coord
local notation "t₀" => S.cross R 0 0

theorem WeylForm.cross_block (i j : G) : S.cross R i j = β (-i) j * t₀ := by
  apply mul_right_cancel₀ (S.gXg_ne R i j)
  rw [h.cross_mul,mul_right_comm,← h.gXg_add,neg_add_cancel,S.gXg_zero,one_mul]

variable [Fintype G] [Fintype D] (vac : S.cross R 0 0 ≠ 0)
include vac

theorem WeylForm.block_mul_cap (H : Matrix M M ℂ) (i j : G) :
    block coord (H * W) i j = block coord H i (-j) * (A (-j) * W₀) := by
  rw [block_mul]
  simp [h.cap_block vac,← eq_neg_iff_add_eq_zero]

theorem WeylForm.mul_cap_block (H : Matrix M M ℂ) (i j : G) :
    block coord (W * H) i j = A i * W₀ * block coord H (-i) j := by
  rw [block_mul]
  simp [h.cap_block vac,add_comm i,← eq_neg_iff_add_eq_zero]

variable [DecidableEq D]

omit h [Fintype G] [Fintype D] [DecidableEq D] in
theorem cyclic_product : W * V * J = t₀ • (1 : Matrix M M ℂ) := by
  apply (S.vacuum_units R vac).1.mul_right_inj.mp
  rw [← mul_assoc,← mul_assoc,S.rotation_cap_cup,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one]

theorem WeylForm.reduced_product :
    W₀ * V₀ * J₀ = (t₀ / Fintype.card G) • (1 : Matrix D D ℂ) := by
  have e := congrArg (fun H => block coord H 0 0) (cyclic_product (S := S) (R := R) vac)
  rw [block_mul,block_smul,block_one,ite_eq_left rfl] at e
  have q (i : G) : block coord (W * V) 0 i = W₀ * V₀ := by
    rw [h.mul_cap_block vac,phaseAction_zero,one_mul,neg_zero,h.cup_block vac,sub_self,
      S.gXg_zero,one_smul]
  simp only [q,h.rotation_zero vac,Finset.sum_const,Finset.card_univ] at e
  have w : (Fintype.card G : ℂ) • (W₀ * V₀ * J₀) = t₀ • (1 : Matrix D D ℂ) := by
    simpa only [Nat.cast_smul_eq_nsmul] using e
  have pos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_inv_mul,← smul_smul,← w,inv_smul_smul₀ pos]

theorem WeylForm.reduced_units : IsUnit J₀ ∧ IsUnit W₀ ∧ IsUnit V₀ := by
  have eq := congrArg Matrix.det (h.reduced_product vac)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at eq
  have pos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ne := eq.trans_ne (pow_ne_zero _ (div_ne_zero vac pos))
  simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact ⟨right_ne_zero_of_mul ne,left_ne_zero_of_mul (left_ne_zero_of_mul ne),
    right_ne_zero_of_mul (left_ne_zero_of_mul ne)⟩

omit [DecidableEq D] in
theorem WeylForm.reduced_reciprocity (i j : G) :
    block coord J i (-j) * (A (-j) * W₀) = A i * W₀ * (block coord J j (-i))ᵀ := by
  have e := congrArg (fun H => block coord H i j) (S.rotation_cap R vac)
  rw [h.block_mul_cap vac,h.mul_cap_block vac,block_transpose] at e
  exact e

theorem WeylForm.rotation_pairing : J₀ * W₀ = W₀ * J₀ᵀ := by
  have e := h.reduced_reciprocity vac 0 0
  rwa [neg_zero,phaseAction_zero,one_mul] at e

theorem WeylForm.phaseAction_rotation (i : G) : A i * J₀ = J₀ * A i := by
  have e := h.reduced_reciprocity vac 0 (-i)
  rw [neg_neg,neg_zero,phaseAction_zero,one_mul,h.rotation_zero vac,
    ← h.rotation_pairing vac] at e
  have q := congrArg (fun H => A i * H) e
  rw [← mul_assoc,h.rotation_corner vac,← mul_assoc,← mul_assoc] at q
  exact (h.reduced_units vac).2.1.mul_left_inj.mp q.symm

theorem WeylForm.phaseAction_pairing (i : G) : A i * W₀ = W₀ * (A (-i))ᵀ := by
  have e := h.reduced_reciprocity vac i 0
  rw [neg_zero,phaseAction_zero,one_mul,h.rotation_zero vac] at e
  have q := congrArg (fun H => H * (A (-i))ᵀ) e
  rw [mul_assoc (A i * W₀),← Matrix.transpose_mul,h.rotation_corner vac,mul_assoc (A i),
    ← h.rotation_pairing vac,← mul_assoc (A i),h.phaseAction_rotation vac,mul_assoc,
    mul_assoc] at q
  exact (h.reduced_units vac).1.mul_right_inj.mp q.symm

variable {ε : ℂ} (sign : ε ^ 2 = 1)
  (mass : (Fintype.card G : ℂ) * S.cross R 0 0 ^ 2 +
    ε * (Fintype.card M : ℂ) * S.cross R 0 0 = 1)
include sign mass

omit [Fintype D] [DecidableEq D] in
theorem WeylForm.pairing_transpose : W₀ᵀ = ε • W₀ := by
  have e := congrArg Matrix.transpose (S.rotation_cup_cap R)
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_smul,Matrix.transpose_one,h.cup_symmetry vac sign mass,
    Matrix.smul_mul,Matrix.mul_smul] at e
  have q : ε • Wᵀ = W := by
    have good := S.vacuum_units R vac
    apply (good.2.2.mul good.1).mul_left_inj.mp
    rw [Matrix.smul_mul,e,← mul_assoc,cyclic_product vac]
  have w : Wᵀ = ε • W := by
    calc
      Wᵀ = ε • ε • Wᵀ := by rw [smul_smul,← pow_two,sign,one_smul]
      _ = _ := by rw [q]
  exact (show _ from congrArg (fun H => block coord H 0 0) w)

end CatLib.FusionMultiplicity.NearGroup

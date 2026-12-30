/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:47:41 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Frame

/-! # Rotation and self-pairing from the sign on the order-two axis -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Frame
open FusionMultiplicity.NearGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private theorem turn_square {x d k : ℂ} (mass : d ^ 2 + 2 * d = 1)
    (sq : x ^ 2 = -1) (row : k * (x-d) = -x-d) :
    x ≠ d ∧ k ^ 2 = -x := by
  have ne : x ≠ d := by
    intro eq
    rw [← eq,sub_self,mul_zero] at row
    have e : x = 0 := by linear_combination row / 2
    norm_num [e] at sq
  refine ⟨ne,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ne))
  rw [← mul_pow,row]
  linear_combination (1+x) * mass + (1+x-2*d) * sq

variable {G : Type} [AddCommGroup G] [Fintype G] (F : Frame G)
  {p : Scalars G} (h : p.Equations) (axis : p.pair F.e F.e = 1)
include h axis

/-- A negative phase on the axis determines the phase off the axis. -/
theorem cube (neg : p.phase F.e = -1) :
    (2 * p.turn) ^ 3 = p.phase F.a := by
  have q := h.gauss
  rw [F.sum,h.phase_zero,F.partner_phase h axis,neg,F.card] at q
  norm_num at q
  have nz : p.phase F.a ≠ 0 := by
    intro eq
    norm_num [eq] at q
  field_simp at q
  linear_combination q

theorem negative (neg : p.phase F.e = -1) :
    2 * p.core F.e ≠ 2 * p.vacuum ∧ p.pair F.a F.a = 2 * p.core F.e := by
  have sq := (F.core_square h axis).trans neg
  have row := F.row h axis
  rw [neg,neg_one_mul] at row
  obtain ⟨ne,k⟩ := turn_square (F.mass h) sq row
  refine ⟨ne,?_⟩
  rw [← h.phase_square,← F.cube h axis neg,← pow_mul,
    show 3 * 2 = 2 * 3 from rfl,pow_mul,k]
  linear_combination -(2 * p.core F.e) * sq

theorem cyclic (neg : p.phase F.e = -1) : p.pair F.a F.a ^ 2 = -1 := by
  rw [(F.negative h axis neg).2,F.core_square h axis,neg]

theorem positive (pos : p.phase F.e = 1) : 2 * p.turn = 1 := by
  have sq := (F.core_square h axis).trans pos
  have row := F.row h axis
  rw [pos,one_mul] at row
  have ne : 2 * p.core F.e ≠ 2 * p.vacuum := by
    intro eq
    rw [eq] at sq
    have z : 2 * p.vacuum = 0 := by linear_combination (F.mass h - sq) / 2
    norm_num [z] at sq
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [one_mul,row]

end CatLib.NearGroupFour.Frame

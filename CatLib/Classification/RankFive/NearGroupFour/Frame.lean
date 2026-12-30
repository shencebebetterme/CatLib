/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:46:50 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ScalarEquations

/-!
# An order-two axis for a near group of order four

Write the four characters in the order 0, e, a, e+a, where e is an
involution. If the self-pairing of e is trivial then its Fourier row
has signs ++−−. The equations on this row and the vacuum row constrain
the phase of e and the rotation coefficient simultaneously.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open FusionMultiplicity.NearGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Coordinates adapted to a nonzero involution. -/
structure Frame (G : Type) [AddCommGroup G] where
  e : G
  a : G
  b : G
  involution : e + e = 0
  partner : e + a = b
  bijective : Function.Bijective ![0,e,a,b]

namespace Frame

variable {G : Type} [AddCommGroup G] (F : Frame G)

def labels : Fin 4 ≃ G := Equiv.ofBijective _ F.bijective

theorem cover (i : G) : i = 0 ∨ i = F.e ∨ i = F.a ∨ i = F.b := by
  obtain ⟨i,rfl⟩ := F.labels.surjective i
  fin_cases i
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

theorem ne : F.e ≠ 0 :=
  F.labels.injective.ne (show (1 : Fin 4) ≠ 0 by decide)

theorem neg : -F.e = F.e := neg_eq_of_add_eq_zero_left F.involution

variable [Fintype G]

include F in
theorem card : Fintype.card G = 4 := (Fintype.card_congr F.labels).symm.trans (Fintype.card_fin _)

theorem sum (v : G → ℂ) : (∑ i, v i) = v 0 + v F.e + v F.a + v F.b := by
  rw [← F.labels.sum_comp,Fin.sum_univ_four]
  rfl

variable {p : Scalars G} (h : p.Equations)
include h F

theorem mass : (2 * p.vacuum) ^ 2 + 2 * (2 * p.vacuum) = 1 := by
  have m := h.mass
  rw [F.card] at m
  norm_num at m
  linear_combination 4 * m

variable (axis : p.pair F.e F.e = 1)
include axis

theorem signs :
    p.pair F.e F.a = -1 ∧ p.pair F.e F.b = -1 := by
  have t := h.pair_add F.e F.e F.a
  rw [F.involution,h.pair_zero,← pow_two,eq_comm] at t
  have z : p.pair F.e F.b = p.pair F.e F.a := by
    rw [← F.partner,h.pair_add',axis,one_mul]
  rw [z,and_self]
  rcases sq_eq_one_iff.mp t with pos|neg
  · apply False.elim
    apply F.ne
    apply h.separates
    intro i
    rcases F.cover i with rfl|rfl|rfl|rfl
    · exact h.pair_zero' _
    · exact axis
    · exact pos
    · exact z.trans pos
  · exact neg

theorem partner_phase : p.phase F.b = -(p.phase F.e * p.phase F.a) := by
  rw [← F.partner,h.phase_add,(F.signs h axis).1,neg_one_mul]

theorem core_square : (2 * p.core F.e) ^ 2 = p.phase F.e := by
  have r := h.opposite F.e F.ne
  rw [F.neg,F.card] at r
  norm_num at r
  have s := (h.phase_square F.e).trans axis
  linear_combination 4 * p.phase F.e * r - 4 * p.core F.e ^ 2 * s

theorem row :
    (2 * p.turn) * (2 * p.core F.e - 2 * p.vacuum) =
      p.phase F.e * (2 * p.core F.e) - 2 * p.vacuum := by
  have sign (i : G) : p.pair (-i) F.e = p.pair F.e i := by
    have t := h.pair_add F.e F.e i
    rw [F.involution,h.pair_zero] at t
    have nz : p.pair F.e i ≠ 0 := left_ne_zero_of_mul (t.symm.trans_ne one_ne_zero)
    apply mul_right_cancel₀ nz
    rw [h.pair_symm F.e i,← h.pair_add,neg_add_cancel,h.pair_zero,
      h.pair_symm i F.e,t]
  have q := h.fourier F.e
  simp only [sign,F.sum,h.pair_zero',axis,(F.signs h axis).1,(F.signs h axis).2,h.origin] at q
  have r := h.core_sum
  rw [F.sum,h.origin] at r
  linear_combination 2 * q + 2 * r

end Frame
end CatLib.NearGroupFour

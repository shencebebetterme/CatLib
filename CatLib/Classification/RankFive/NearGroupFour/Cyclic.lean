/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:17 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Axis

/-! # Rigidity of the cyclic near-group scalar system of order four -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Cyclic
open FusionMultiplicity.NearGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- The unique order-two element and the two generators. -/
def frame : Frame (Fin 4) where
  e := 2
  a := 1
  b := 3
  involution := rfl
  partner := rfl
  bijective := by decide +kernel

variable {p q : Scalars (Fin 4)} (h : p.Equations)
include h

private theorem row_one (i : Fin 4) : p.pair 1 i = p.pair 1 1 ^ i.val := by
  fin_cases i
  · exact (h.pair_zero' _).trans (pow_zero _).symm
  · exact (pow_one _).symm
  · exact (h.pair_add' 1 1 1).trans (pow_two _).symm
  · change p.pair 1 (2+1) = _ ^ 3
    rw [h.pair_add',show (2 : Fin 4) = 1+1 from rfl,h.pair_add',pow_succ,pow_two]

theorem pair (i j : Fin 4) :
    p.pair i j = (p.pair 1 1 ^ j.val) ^ i.val := by
  rw [← row_one h]
  fin_cases i
  · exact (h.pair_zero _).trans (pow_zero _).symm
  · exact (pow_one _).symm
  · exact (h.pair_add 1 1 j).trans (pow_two _).symm
  · change p.pair (2+1) j = _ ^ 3
    rw [h.pair_add,show (2 : Fin 4) = 1+1 from rfl,h.pair_add,pow_succ,pow_two]

private theorem second (i : Fin 4) : p.pair 2 i = (p.pair 1 1 ^ 2) ^ i.val := by
  rw [pair h,← pow_mul,mul_comm, pow_mul]
  rfl

theorem primitive : p.pair 1 1 ^ 2 = -1 := by
  have sq : p.pair 2 1 ^ 2 = 1 := by
    rw [pow_two,← h.pair_add]
    exact h.pair_zero _
  rw [second h,show (1 : Fin 4).val = 1 from rfl,pow_one] at sq
  rcases sq_eq_one_iff.mp sq with pos|neg
  · exact absurd (h.separates 2 (fun i => by rw [second h,pos,one_pow])) (by decide)
  · exact neg

theorem axis : p.pair 2 2 = 1 := by
  rw [second h,primitive h,show (2 : Fin 4).val = 2 from rfl]
  norm_num

theorem negative : p.phase 2 = -1 := by
  change p.phase (1+1) = _
  rw [h.phase_add,← pow_two,h.phase_square,← pow_two,primitive h]

theorem phase : p.phase 1 = (2 * p.turn) ^ 3 :=
  (frame.cube h (axis h) (negative h)).symm

theorem second_core : 2 * p.core 2 = p.pair 1 1 :=
  (frame.negative h (axis h) (negative h)).2.symm

theorem turn :
    (2 * p.turn) * (p.pair 1 1 - 2 * p.vacuum) = -p.pair 1 1 - 2 * p.vacuum := by
  rw [← second_core h,← neg_one_mul,← negative h]
  exact frame.row h (axis h)

end CatLib.NearGroupFour.Cyclic

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:56 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Cyclic

/-! # The cyclic scalar invariants up to reversal of the two generators -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Cyclic
open FusionMultiplicity.NearGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {p q : Scalars (Fin 4)} (h : p.Equations) (g : q.Equations)
  (m : p.pair 1 1 = q.pair 1 1) (v : p.vacuum = q.vacuum)
include h g m v

theorem turn_eq : p.turn = q.turn := by
  have ne : p.pair 1 1 ≠ 2 * p.vacuum := by
    rw [← second_core h]
    exact (frame.negative h (axis h) (negative h)).1
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [turn h,m,v,turn g]

theorem phase_eq (i : Fin 4) : p.phase i = q.phase i := by
  have e : p.phase 1 = q.phase 1 := by rw [phase h,phase g,turn_eq h g m v]
  fin_cases i
  · exact h.phase_zero.trans g.phase_zero.symm
  · exact e
  · exact (negative h).trans (negative g).symm
  · exact (h.phase_neg 1).trans (e.trans (g.phase_neg 1).symm)

omit v in
private theorem core_two_eq : p.core 2 = q.core 2 := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [second_core h,second_core g,m]

private theorem third_eq :
    p.core 1 + p.core 3 = q.core 1 + q.core 3 ∧
    p.core 1 * p.core 3 = q.core 1 * q.core 3 := by
  have nz : p.turn ≠ 0 := by
    intro z
    have t := h.gauss
    norm_num [z] at t
  constructor
  · have hs := h.core_sum.trans ((congrArg Neg.neg v).trans g.core_sum.symm)
    rw [← turn_eq h g m v] at hs
    have eq := mul_left_cancel₀ nz hs
    rw [Fin.sum_univ_four,Fin.sum_univ_four,h.origin,g.origin,v,core_two_eq h g m] at eq
    linear_combination eq
  · have a := h.opposite 1 (by decide)
    have c := g.opposite 1 (by decide)
    rw [← phase_eq h g m v,phase h,mul_assoc] at c
    rw [phase h,mul_assoc] at a
    exact mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero (by norm_num) nz)) (a.trans c.symm)

theorem equivalent : ∃ f : Fin 4 ≃+ Fin 4, p = q.comap f := by
  obtain ⟨s,r⟩ := third_eq h g m v
  have eq : (p.core 1 - q.core 1) * (p.core 1 - q.core 3) = 0 := by
    linear_combination p.core 1 * s - r
  have turn := turn_eq h g m v
  have phase := phase_eq h g m v
  have same : ∀ i j : Fin 4, p.pair i j = q.pair i j := by
    intro i j
    rw [pair h,pair g,m]
  have n := core_two_eq h g m
  have z : p.core 0 = q.core 0 := by rw [h.origin,g.origin,v]
  rcases mul_eq_zero.mp eq with l|l <;> replace l := sub_eq_zero.mp l
  · refine ⟨AddEquiv.refl _,Scalars.ext same phase (turn_eq h g m v) v ?_⟩
    intro i
    change p.core i = q.core i
    fin_cases i
    · exact z
    · exact l
    · exact n
    · change p.core 3 = q.core 3
      linear_combination s - l
  · refine ⟨AddEquiv.neg _,Scalars.ext ?_ ?_ turn v ?_⟩
    · intro i j
      change p.pair i j = q.pair (-i) (-j)
      rw [same]
      have inv := g.pair_add (-i) i j
      rw [neg_add_cancel,g.pair_zero] at inv
      apply mul_left_cancel₀ (left_ne_zero_of_mul (inv.symm.trans_ne one_ne_zero))
      rw [← inv,← g.pair_add',add_neg_cancel,g.pair_zero']
    · intro i
      exact (phase i).trans (g.phase_neg _).symm
    · intro i
      change p.core i = q.core (-i)
      fin_cases i
      · exact z
      · exact l
      · exact n
      · change p.core 3 = q.core 1
        linear_combination s - l

end CatLib.NearGroupFour.Cyclic

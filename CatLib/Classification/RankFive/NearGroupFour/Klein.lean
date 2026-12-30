/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:49:43 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Axis

/-! # The Klein four scalar equations exclude an alternating pairing -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Klein
open FusionMultiplicity.NearGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

abbrev Plane := Fin 2 × Fin 2
abbrev diag : Plane := (1,1)
abbrev first : Plane := (1,0)
abbrev second : Plane := (0,1)

/-- Frame with the diagonal vector on the order-two axis. -/
def frame : Frame Plane where
  e := diag
  a := first
  b := second
  involution := rfl
  partner := rfl
  bijective := by decide +kernel

/-- A transposition of any two nonzero vectors is additive on the Klein plane. -/
def swap (x y : Plane) (nx : x ≠ 0) (ny : y ≠ 0) : Plane ≃+ Plane where
  toEquiv := Equiv.swap x y
  map_add' := (show ∀ x y : Plane, x ≠ 0 → y ≠ 0 → ∀ a b,
    Equiv.swap x y (a+b) = Equiv.swap x y a + Equiv.swap x y b by decide +kernel)
      x y nx ny

theorem double (i : Plane) : i + i = 0 := by revert i; decide +kernel
theorem neg (i : Plane) : -i = i := neg_eq_of_add_eq_zero_left (double i)

variable {p : Scalars Plane} (h : p.Equations)
include h

theorem square (x y : Plane) : p.pair x y ^ 2 = 1 := by
  rw [pow_two,← h.pair_add,double,h.pair_zero]

theorem diagonal (x y : Plane) : p.pair (x+y) (x+y) = p.pair x x * p.pair y y := by
  rw [h.pair_add,h.pair_add',h.pair_add',h.pair_symm y x]
  linear_combination p.pair x x * p.pair y y * square h x y

theorem exists_axis : ∃ x : Plane, x ≠ 0 ∧ p.pair x x = 1 := by
  rcases sq_eq_one_iff.mp (square h first first) with h₁|h₁
  · exact ⟨first,by decide,h₁⟩
  rcases sq_eq_one_iff.mp (square h second second) with h₂|h₂
  · exact ⟨second,by decide,h₂⟩
  refine ⟨first+second,by decide,?_⟩
  rw [diagonal h,h₁,h₂,neg_mul_neg,one_mul]

theorem axis_phase (x : Plane) (nx : x ≠ 0) (axis : p.pair x x = 1) : p.phase x = 1 := by
  let f := swap diag x (by decide) nx
  have t : f frame.e = x := Equiv.swap_apply_left _ _
  have a : (p.comap f).pair frame.e frame.e = 1 := by
    change p.pair (f frame.e) (f frame.e) = _
    rw [t,axis]
  rw [← t]
  change (p.comap f).phase frame.e = _
  have q := h.comap f
  rcases sq_eq_one_iff.mp ((q.phase_square _).trans a) with pos|neg
  · exact pos
  have bad := frame.cyclic q a neg
  rw [square q] at bad
  norm_num at bad

variable (axis : p.pair diag diag = 1)
include axis

theorem diag_phase : p.phase diag = 1 := axis_phase h diag (by decide) axis

theorem turn : 2 * p.turn = 1 := frame.positive h axis (diag_phase h axis)

theorem second_phase : p.phase second = -p.phase first := by
  have t := frame.partner_phase h axis
  change p.phase second = -(p.phase diag * p.phase first) at t
  rw [diag_phase h axis,one_mul] at t
  exact t

theorem nonalternating : p.pair first first = -1 := by
  rcases sq_eq_one_iff.mp (square h first first) with pos | neg
  · have s : p.pair second second = 1 :=
      (diagonal h diag first).trans (by rw [axis,pos,one_mul])
    have bad := second_phase h axis
    rw [axis_phase h _ (by decide) pos,axis_phase h _ (by decide) s] at bad
    norm_num at bad
  · exact neg

end CatLib.NearGroupFour.Klein

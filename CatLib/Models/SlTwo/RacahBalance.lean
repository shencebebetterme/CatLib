/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:02:08 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFrame

/-! # Balance and width of the oriented Racah sum

The three admissible faces force integral half-perimeters on the fourth face
and on the quadrilaterals. In a mixed orientation the final factor of the
series recurrence is `[k+2-(t+1)]`, which equals `[t+1]` by reflection.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

variable {k : ℕ} {a b c e x p z t : Weight k}

/-- The shift of a lower bound by `-1` and of an upper bound by `+1`
preserves the admissible widths. In the last orientation the level itself
shifts up, but the shifted face contains `z > c` and was already positive. -/
private theorem shifted_width {w : Frame}
    (lower : 0 ≤ w.i ∧ 0 ≤ w.j ∧ 0 ≤ w.r ∧ 0 ≤ w.s)
    (upper : w.l ≤ w.i+k ∧ w.m ≤ w.i+k ∧ w.u ≤ w.i+k ∧ w.v ≤ w.i+k)
    (level : w.l = k ∨ w.m = k ∨ w.u = k ∨ (w.v = k ∧ 1 ≤ w.r)) :
    min (min w.l w.m) (min w.u (w.v+1)) - min (min w.i w.j) (min (w.r-1) w.s) ≤ k+1 ∧
    max (max w.l w.m) (max w.u (w.v+1)) - max (max w.i w.j) (max (w.r-1) w.s) ≤ k+1 := by
  constructor
  · rcases level with h | h | h | h <;> omega
  · omega

/-- The two width bounds of the shifted series hold in all four orientations. -/
theorem frame_width (a b c e x p z t : Weight k)
    (hab : (channels k).allows a b x) (hbz : (channels k).allows b z t)
    (hat : (channels k).allows a t e) :
    let w := frame k a b c e x p z t
    min (min w.l w.m) (min w.u (w.v+1)) - min (min w.i w.j) (min (w.r-1) w.s) ≤ k+1 ∧
    max (max w.l w.m) (max w.u (w.v+1)) - max (max w.i w.j) (max (w.r-1) w.s) ≤ k+1 := by
  have parity : Even (x.val + z.val + e.val) := by
    rw [allows_iff, fusion_eq_one_iff, Nat.even_iff] at hab hbz hat
    rw [Nat.even_iff]
    omega
  rw [Nat.even_iff] at parity
  dsimp only
  apply shifted_width
  all_goals
    by_cases hp : e < p <;> by_cases hz : c < z <;>
      simp only [frame, hp, hz, decide_true, decide_false, Frame.orient, base,
        true_or, or_true, true_and] <;> simp only [Fin.lt_def] at hz <;> omega

/-- Face and quadrilateral half-perimeters give the balance condition.
The nonconstant bracket from the recurrence is the weight-`t` dimension. -/
theorem frame_balance (a b c e x p z t : Weight k)
    (hab : (channels k).allows a b x) (hbz : (channels k).allows b z t)
    (hat : (channels k).allows a t e) :
    let w := frame k a b c e x p z t
    w.l+w.m+w.u+(w.v+1) = w.i+w.j+(w.r-1)+w.s+k+2 ∧
      bracket k (w.u+(w.v+1)-w.i-w.j) = qdim k t := by
  rw [allows_iff, fusion_eq_one_iff, Nat.even_iff] at hab hbz hat
  have dim : bracket k ((t.val+1 : ℕ) : ℤ) = qdim k t :=
    (bracket_nat k (t.val+1)).trans (qNumber_succ k t)
  have reflected : bracket k (k+2-((t.val+1 : ℕ) : ℤ)) = qdim k t :=
    (bracket_reflect k _).trans dim
  intro w
  constructor
  · by_cases hp : e < p <;> by_cases hz : c < z <;>
      simp only [w, frame, hp, hz, decide_true, decide_false, Frame.orient, base] <;> omega
  · by_cases hp : e < p <;> by_cases hz : c < z <;>
      simp only [w, frame, hp, hz, decide_true, decide_false, Frame.orient, base]
    · exact (congrArg (bracket k) (by omega)).trans dim
    · exact (congrArg (bracket k) (by omega)).trans reflected
    · exact (congrArg (bracket k) (by omega)).trans reflected
    · exact (congrArg (bracket k) (by omega)).trans dim

/-- The two shifted tetrahedral sums satisfy the contiguous relation
`U S₋ + V S₊ = M [t+1] S`. Only three faces are needed. -/
theorem frame_recurrence_of_faces (a b c e x p z t : Weight k)
    (hab : (channels k).allows a b x) (hbz : (channels k).allows b z t)
    (hat : (channels k).allows a t e) :
    let w := frame k a b c e x p z t
    w.U k * w.down.sum k + w.V k * w.up.sum k = w.M k * qdim k t * w.sum k := by
  intro w
  obtain ⟨balance, dim⟩ := frame_balance a b c e x p z t hab hbz hat
  have h := series_recurrence k w.i w.j (w.r-1) w.s w.l w.m w.u (w.v+1)
    balance (frame_width a b c e x p z t hab hbz hat)
  change bracket k (w.u+(w.v+1)-w.i-w.j) = qdim k t at dim
  rw [dim, sub_add_cancel, show w.v+1-1 = w.v by omega,
    show w.v+1-w.i = w.v-w.i+1 by omega, show w.v+1-w.j = w.v-w.j+1 by omega,
    show w.l-(w.r-1) = w.l-w.r+1 by omega, show w.m-(w.r-1) = w.m-w.r+1 by omega,
    add_comm] at h
  exact h

/-- The oriented series recurrence on every admissible generator pentagon. -/
theorem frame_recurrence (hk : 1 ≤ k)
    (hab : (channels k).allows a b x) (_hxc : (channels k).allows x c p)
    (_hpe : (channels k).allows p ⟨1, by omega⟩ e)
    (_hcz : (channels k).allows c ⟨1, by omega⟩ z)
    (hbz : (channels k).allows b z t) (hat : (channels k).allows a t e) :
    let w := frame k a b c e x p z t
    w.U k * w.down.sum k + w.V k * w.up.sum k = w.M k * qdim k t * w.sum k :=
  frame_recurrence_of_faces a b c e x p z t hab hbz hat

end CatLib.SlTwo.Racah

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:00:22 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFundamentalOrthogonality
public import CatLib.Models.SlTwo.RacahReverse

/-! # Transposing a Racah matrix while fixing the last input

A second tetrahedral reflection fixes the external labels `a,c`.
It converts column orthogonality at `c = 1` to row orthogonality
without moving the fundamental weight to a different edge.
-/

@[expose] public section
namespace CatLib.SlTwo

/-- Unconditional row orthogonality for `F(a,b,1;d)` on the entire level alcove. -/
theorem racahF_rows_one {k : ℕ} (hk : 1 ≤ k) (a b d x y : Weight k) :
    let c : Weight k := ⟨1, by omega⟩
    ∑ z, racahF k a b c d x z * racahF k a b c d y z =
      if x = y ∧ ((channels k).allows a b x && (channels k).allows x c d) then 1 else 0 := by
  intro c
  have h : ∑ z, racahF k a d c b z x * racahF k a d c b z y =
      if x = y ∧ ((channels k).allows d c x && (channels k).allows a x b) then 1 else 0 :=
    racahF_columns_one hk a d b x y
  have swap : (channels k).allows a x b = (channels k).allows a b x := by
    rw [channels_symmetric k a x, channels_reflect k x a b, channels_symmetric k b a]
  simpa only [racahF_swap_output k a d c b, channels_reflect k d c x, swap,
    Bool.and_comm ((channels k).allows x c d)] using h

end CatLib.SlTwo

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:04:32 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Unique
public import CatLib.Models.RankFour.SPrime.Models

/-! # Complete gauge classification for S′

Both diagonal coefficients on a generator cube with output the
involution are equal. They are unaffected by a gauge and read off the
phase without choosing one of the two dual generators.
-/

@[expose] public section
namespace CatLib.RankFour.SPrime
open FSymbol Symbols

namespace Symbols

private theorem pivot {z : ℂ} {a b c d x y : Label}
    (h : entry false a b c d x y = ⟨2,0,0,0⟩) : symbol z a b c d x y = 1 := by
  norm_num [symbol,h,Cycl.eval]

theorem pivots (z : ℂ) : Pivots (symbol z) := by
  constructor <;> apply pivot <;> decide

theorem last (z : ℂ) : symbol z 2 3 3 2 2 2 = 1 := pivot (by decide)

theorem parameter (z : ℂ) : symbol z 3 3 2 1 2 3 = z := by
  have h : entry false 3 3 2 1 2 3 = ⟨0,2,0,0⟩ := by decide
  rw [symbol,h]
  norm_num [Cycl.eval]

theorem cube (z : ℂ) (i : Label) (hi : i = 2 ∨ i = 3 := by decide) :
    symbol z i i i 1 i i = -z := by
  have h : entry false i i i 1 i i = ⟨0,-2,0,0⟩ := by rcases hi with rfl|rfl <;> decide
  rw [symbol,h]
  norm_num [Cycl.eval]
  ring

end Symbols

/-- Construct the full normalized associator, preserving the unit vertices. -/
theorem Admissible.normalForm {F : Symbol} (h : Admissible F) :
    ∃ (z : Phase) (g : Label → Label → Label → ℂˣ), UnitalGauge 0 g ∧
      gauge g F = symbol z := by
  obtain ⟨a,u,p⟩ := Admissible.normalize h
  obtain ⟨b,v,q,l⟩ := Admissible.complete (h.rescale u) p
  have k := (h.rescale u).rescale v
  let z : Phase := ⟨_, (Admissible.constraints k q).phase⟩
  refine ⟨z,b*a,v.mul u,?_⟩
  rw [gauge_mul]
  exact Admissible.unique k q (TensorModel.admissible z) (pivots z)
    (parameter z).symm (l.trans (last z).symm)

/-- The parameter from either diagonal cube is the unique gauge class. -/
theorem Admissible.classifies {F : Symbol} (h : Admissible F) (z : Phase) (i : Label)
    (hi : i = 2 ∨ i = 3 := by decide) :
    (∃ g, UnitalGauge 0 g ∧ gauge g F = symbol z) ↔ F i i i 1 i i = -z.val := by
  constructor
  · rintro ⟨g,_,e⟩
    rw [← gauge_cube g F, e, cube _ i hi]
  · intro e
    obtain ⟨w,g,u,r⟩ := Admissible.normalForm h
    rw [← gauge_cube g F, r, cube _ i hi] at e
    have : w = z := Subtype.ext (neg_injective e)
    subst z
    exact ⟨g,u,r⟩

end CatLib.RankFour.SPrime

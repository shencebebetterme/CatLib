/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:46:00 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.InvertibleForms
public import CatLib.Classification.RankTwo.ClosedSquare
public import CatLib.Models.RankFour.Membership

/-! # Table 1 in the one-sided free-involution case -/

@[expose] public section
open CategoryTheory
namespace CatLib.RankFour

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- If one of the two free-action coefficients vanishes, a closed rank-two
subcategory forces the other coefficient to be at most one. The resulting
based ring is the Klein four group ring or Fibonacci times C₂. -/
theorem free_one_sided_listed (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    {a b : ℕ} (ht : categoryTable ℂ e = freeInvolutionTable a b) (one : a = 0 ∨ b = 0) :
    Model.kleinFour.Represents C ∨ Model.fibonacciTimesC2.Represents C := by
  rcases one with rfl | rfl
  · have bound := RankTwo.closed_square_multiplicity_le_one e hu (show (3 : Fin 4) ≠ 0 by decide)
      (by rw [ht]; rfl) (by
        intro k ku kj
        rw [ht]
        fin_cases k <;> first | rfl | contradiction)
    rw [ht] at bound
    change b ≤ 1 at bound
    interval_cases b
    · left
      apply (Model.kleinFour.represents_iff e).mpr
      rw [ht]
      exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
    · right
      apply (Model.fibonacciTimesC2.represents_iff e).mpr
      rw [ht]
      exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  · have bound := RankTwo.closed_square_multiplicity_le_one e hu (show (2 : Fin 4) ≠ 0 by decide)
      (by rw [ht]; rfl) (by
        intro k ku kj
        rw [ht]
        fin_cases k <;> first | rfl | contradiction)
    rw [ht] at bound
    change a ≤ 1 at bound
    interval_cases a
    · left
      apply (Model.kleinFour.represents_iff e).mpr
      rw [ht]
      exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
    · right
      apply (Model.fibonacciTimesC2.represents_iff e).mpr
      rw [ht]
      refine ⟨Equiv.swap 2 3, ?_⟩
      decide +kernel

end CatLib.RankFour

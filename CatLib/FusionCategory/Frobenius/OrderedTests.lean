module

public import CatLib.FusionCategory.Frobenius.BoundaryRank
public import CatLib.FusionCategory.Frobenius.FiveBoundary
public import CatLib.FusionCategory.Frobenius.SimpleChamber
public import CatLib.FusionCategory.Frobenius.SmallComparisons

/-! # Joint reduction of the two ordered inputs -/

@[expose] public section
namespace CatLib.Frobenius.External

theorem ordered_inputs_iff : OrderedForms ∧ OrderedBoundary ↔
    (∀ r, 3 ≤ r → SimpleChambers r) ∧
    (∀ n r, 6 ≤ n → 3 ≤ r → LargeSimpleFaces n r) := by
  rw [orderedForms_iff,orderedBoundary_iff]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨fun r hr => (orderedFormsAt_iff_simple (by omega)).mp (h r hr),
      fun n r _ hr => orderedBoundaryAt_iff_simple.mp (d n r hr)⟩
  rintro ⟨h,d⟩
  have forms (r) (hr : 3 ≤ r) : OrderedFormsAt r :=
    (orderedFormsAt_iff_simple (by omega)).mpr (h r hr)
  refine ⟨forms,fun n r hr => ?_⟩
  by_cases large : 6 ≤ n
  · exact orderedBoundaryAt_iff_simple.mpr (d n r large hr)
  by_cases five : n = 5
  · subst n
    exact (forms r hr).boundary_five
  intro S ok size
  have := Finset.card_le_card ok
  rw [Nat.card_Icc] at this
  omega

end CatLib.Frobenius.External

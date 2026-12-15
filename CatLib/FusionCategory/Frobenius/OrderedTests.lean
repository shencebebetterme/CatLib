module

public import CatLib.FusionCategory.Frobenius.TripleBoundary
public import CatLib.FusionCategory.Frobenius.FiveActive
public import CatLib.FusionCategory.Frobenius.SimpleChamber
public import CatLib.FusionCategory.Frobenius.SmallComparisons

/-! # Joint reduction of the two ordered inputs -/

@[expose] public section
namespace CatLib.Frobenius.External

theorem OrderedFormsAt.rank_two {n r : ℕ} {S : Finset ℕ} (forms : OrderedFormsAt r)
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) : FaceDetection n r S 2 := by
  rcases size.eq_or_lt with e|lt
  · intro B _ _ ss b hb
    exact forms.five_active ok e.symm B ss b
      (fun j => (Boundary.trivialAlong_iff _ _).mp (hb j))
  exact boundary_rank_le ok size lt

theorem ordered_inputs_iff : OrderedForms ∧ OrderedBoundary ↔
    (∀ r, 3 ≤ r → SimpleChambers r) ∧
    (∀ n r, 6 ≤ n → 3 ≤ r → TripleTestsFrom 6 n r) := by
  rw [orderedForms_iff,orderedBoundary_iff]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨fun r hr => (orderedFormsAt_iff_simple (by omega)).mp (h r hr),
      fun n r _ hr S ok size => orderedBoundaryAt_iff_triples.mp (d n r hr) S ok (by omega)⟩
  rintro ⟨h,d⟩
  have forms (r) (hr : 3 ≤ r) : OrderedFormsAt r :=
    (orderedFormsAt_iff_simple (by omega)).mpr (h r hr)
  refine ⟨forms,fun n r hr => orderedBoundaryAt_iff_triples.mpr ?_⟩
  intro S ok size B _ irr bound triple
  rcases size.eq_or_lt with e|lt
  · exact Chord.joint_five ok e.symm B irr (forms r hr)
  have := Finset.card_le_card ok
  rw [Nat.card_Icc] at this
  exact d n r (by omega) hr S ok lt B irr bound triple

end CatLib.Frobenius.External

module

public import CatLib.FusionCategory.Frobenius.BoundaryNeighbors
public import CatLib.FusionCategory.Frobenius.TripleBoundary
public import CatLib.FusionCategory.Frobenius.FiveActive
public import CatLib.FusionCategory.Frobenius.OddBoundary
public import CatLib.FusionCategory.Frobenius.PacketRank
public import CatLib.FusionCategory.Frobenius.PacketCodimension
public import CatLib.FusionCategory.Frobenius.SimpleChamber
public import CatLib.FusionCategory.Frobenius.SmallComparisons
public import CatLib.FusionCategory.Frobenius.SixBoundary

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

theorem OrderedFormsAt.rank_three {n r : ℕ} {S : Finset ℕ} (forms : OrderedFormsAt r)
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) : FaceDetection n r S 3 := by
  rcases size.eq_or_lt with e|lt
  · intro B _ _ ss b hb
    exact forms.five_active ok e.symm B ss b
      (fun j => (Boundary.trivialAlong_iff _ _).mp (hb j))
  exact boundary_above_rank hr ok lt lt

theorem OrderedFormsAt.rank_four {n r : ℕ} {S : Finset ℕ} (forms : OrderedFormsAt r)
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) : FaceDetection n r S 4 := by
  rcases size.eq_or_lt with e|lt
  · intro B _ _ ss b hb
    exact forms.five_active ok e.symm B ss b
      (fun j => (Boundary.trivialAlong_iff _ _).mp (hb j))
  exact boundary_chain hr ok lt lt

theorem OrderedFormsAt.rank_five {n r : ℕ} {S : Finset ℕ} (forms : OrderedFormsAt r)
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) : FaceDetection n r S 5 := by
  rcases size.eq_or_lt with e|lt
  · intro B _ _ ss b hb
    exact forms.five_active ok e.symm B ss b
      (fun j => (Boundary.trivialAlong_iff _ _).mp (hb j))
  exact boundary_below_marks hr ok lt lt

open Boundary Disk.Cuts Module in
/-- With ordered forms, independent boundary tests have 6 ≤ s ≤ d. -/
def RemainingBoundary (n r : ℕ) : Prop :=
  ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 6 ≤ S.card →
    ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
      B.ρ.IsIrreducible → S.card ≤ finrank ℂ B → S.card + (S.card - 4) / 3 ≤ finrank ℂ B + 1 →
      Chord.Neighbors B.ρ.toHomUnits →
      (∀ T ⊆ S, S.card ≤ T.card + finrank ℂ (fixedOnMarks B T) + 1) →
      Chord.LargeWindow B.ρ →
        JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B

theorem ordered_inputs_iff : OrderedForms ∧ OrderedBoundary ↔
    (∀ r, 3 ≤ r → SimpleChambers r) ∧
    (∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) := by
  rw [orderedForms_iff,orderedBoundary_iff]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨fun r hr => (orderedFormsAt_iff_simple (by omega)).mp (h r hr),
      fun n r _ hr S ok size B _ irr _ _ _ _ _ =>
        (d n r hr).faces ok (by omega) _ B rfl inferInstance⟩
  rintro ⟨h,d⟩
  have forms (r) (hr : 3 ≤ r) : OrderedFormsAt r :=
    (orderedFormsAt_iff_simple (by omega)).mpr (h r hr)
  refine ⟨forms,fun n r hr => orderedBoundaryAt_iff_simple.mpr ?_⟩
  intro S ok size B _ irr _
  rcases size.eq_or_lt with e|lt
  · exact Chord.joint_five ok e.symm B irr (forms r hr)
  have := Finset.card_le_card ok
  rw [Nat.card_Icc] at this
  by_cases le : S.card ≤ Module.finrank ℂ B
  · intro b hb
    by_contra bad
    have near := Chord.boundary_neighbors B (by omega) ok (by omega) irr b hb bad
    have count : S.card + (S.card - 4) / 3 ≤ Module.finrank ℂ B + 1 := by
      by_contra! small
      exact bad (boundary_triples (by omega) ok (by omega) small B rfl inferInstance b hb)
    exact bad (d n r (by omega) hr S ok lt B irr le count near
      (Chord.fixed_bound B (by omega) ok lt irr b hb bad)
      (Chord.largeWindow_of_failure (by omega) ok (by omega) irr hb bad) b hb)
  exact boundary_below_marks (by omega) ok lt (not_le.mp le) B rfl inferInstance

end CatLib.Frobenius.External

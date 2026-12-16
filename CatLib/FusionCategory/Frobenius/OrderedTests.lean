module

public import CatLib.FusionCategory.Frobenius.BoundaryNeighbors
public import CatLib.FusionCategory.Frobenius.TripleBoundary
public import CatLib.FusionCategory.Frobenius.FiveActive
public import CatLib.FusionCategory.Frobenius.OddBoundary
public import CatLib.FusionCategory.Frobenius.PacketRank
public import CatLib.FusionCategory.Frobenius.PacketCodimension
public import CatLib.FusionCategory.Frobenius.SimpleChamber
public import CatLib.FusionCategory.Frobenius.SmallComparisons
public import CatLib.FusionCategory.Frobenius.DiagonalRank
public import CatLib.FusionCategory.Frobenius.ThinNeighbors
public import CatLib.FusionCategory.Frobenius.FanProduct
public import CatLib.FusionCategory.Frobenius.StrictBands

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

theorem OrderedFormsAt.rank_six {n r : ℕ} {S : Finset ℕ} (forms : OrderedFormsAt r)
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) : FaceDetection n r S 6 := by
  rcases size.eq_or_lt with e|lt
  · intro B _ _ ss b hb
    exact forms.five_active ok e.symm B ss b
      (fun j => (Boundary.trivialAlong_iff _ _).mp (hb j))
  exact boundary_rank_six hr ok lt (by omega)

open Boundary Disk.Cuts Module in
/-- With ordered forms, independent boundary tests require 6 ≤ s and 3s ≤ d+11. -/
def RemainingBoundary (n r : ℕ) : Prop :=
  ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 6 ≤ S.card →
    ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
      B.ρ.IsIrreducible → 3 * S.card ≤ finrank ℂ B + 11 →
      (∀ a b c z : S, Chord.Gap a b → Chord.Gap b c → (∀ u : S, a ≤ u ∧ u ≤ z) →
        S.card ≤ 2 * Chord.imageDim (B.ρ (Chord.bothEnds n r a c) - 1) + 2) →
      (7 ≤ S.card → Chord.ShortProducts B.ρ) →
      (∀ a t z : S, a < t → Chord.Gap t z → (∀ u : S, a ≤ u ∧ u ≤ z) →
        S.card ≤ 2 * Chord.imageDim (B.ρ (Chord.bothEnds n r a t) - 1) + 2) →
      Chord.MovesNeighbors B.ρ →
      (∀ T ⊆ S, S.card ≤ T.card + finrank ℂ (fixedOnMarks B T) + 1) →
      (∀ a b : S, 2*S.card + finrank ℂ (LinearMap.range (B.ρ (Chord.bothEnds n r a b) - 1))
        ≤ finrank ℂ B + 8) →
      Chord.SparseFans B.ρ → Chord.LargeNeighbors B.ρ →
        JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B

theorem ordered_inputs_iff : OrderedForms ∧ OrderedBoundary ↔
    (∀ r, 3 ≤ r → SimpleChambers r) ∧
    (∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) := by
  rw [orderedForms_iff,orderedBoundary_iff]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨fun r hr => (orderedFormsAt_iff_simple (by omega)).mp (h r hr),
      fun n r _ hr S ok size B _ irr _ _ _ _ _ _ _ _ _ =>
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
  intro b hb
  by_contra bad
  choose x hx using Chord.omitted B b ok (by omega) hb
  have w : Chord.WindowWitness B b x := ⟨by omega,ok,by omega,irr,hb,bad,hx⟩
  have rank := w.strict_bands lt
  exact bad (d n r (by omega) hr S ok lt B irr rank
    (fun _ _ _ _ => w.first_linear lt)
    w.short_products (fun _ _ _ => w.outer_rank lt) w.moves_neighbors
    (Chord.fixed_bound B (by omega) ok lt irr b hb bad)
    (w.diagonal_rank lt (by omega))
    (w.sparse_fans lt) w.large_neighbors b hb)

end CatLib.Frobenius.External

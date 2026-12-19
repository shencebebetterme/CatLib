/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:06:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMotionTests

/-! # Theorem 1.1 with the packet motion tests -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory External Disk.Cuts Boundary PathGeometry Module
open External.Chord External.Chord.Defect
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace PathGeometry

/-- Remaining matrix certificates after the tests on all packet subrepresentations. -/
def MotionWordTests : Prop :=
  ∀ (n r : ℕ), 6 ≤ n → 3 ≤ r →
    ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 6 ≤ S.card →
      ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
        B.ρ.IsIrreducible → 3*S.card + S.card%2 ≤ finrank ℂ B + 11 →
        Chord.quadraticRank S.card ≤ finrank ℂ B →
        MovesNeighbors B.ρ → SparseFans B.ρ → LargeNeighbors B.ρ → StrictImages B →
        EnoughFixed B → StrictSplits B → NeighborImages B → PacketTest.Necessary B →
        PacketTest.EnoughQuotients B → PacketTest.TriangleTests B → PacketTest.FanTests B →
        PacketTest.StrictValues B → PacketTest.EnoughTail B → PacketTest.HasFrames B →
        PacketTest.HasMatched B →
        (∀ p q : S, Gap p q → PacketTest.MotionTests B p q) →
        ∃ i : S, PacketTest.MatrixCertificate B i

theorem motion_word_tests_iff : MotionWordTests ↔ WordTests := by
  constructor
  · intro h n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans values excess frames shared
    by_cases t : ∀ p q : S, Gap p q → PacketTest.MotionTests B p q
    · exact h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
        packets quotients triangles fans values excess frames shared t
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨⟨x,hx⟩, PacketTest.certificates_of_motion_failure ok (by omega) (by omega) irr t _⟩
  intro h n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans values excess frames shared _
  exact h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans values excess frames shared

theorem motion_boundary_iff (five : ∀ r, 3 ≤ r → PentagonTests r) :
    MotionWordTests ↔ OrderedBoundary :=
  motion_word_tests_iff.trans (word_tests_iff five)

end PathGeometry

namespace Palcoux
theorem theorem11_of_motion_tests (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (h : MotionWordTests) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C :=
  theorem11_of_word_certificates eg braid five (motion_word_tests_iff.mp h) C

end Palcoux
end CatLib.Frobenius

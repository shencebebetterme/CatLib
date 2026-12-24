/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:29:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMinimumTests

/-! # Theorem 1.1 after exclusion of the minimum first-packet dimension -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory External Disk.Cuts Boundary PathGeometry Module
open External.Chord External.Chord.Defect
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace PathGeometry

/-- At seven or more marks only larger first packets remain. -/
def MinimumWordTests : Prop :=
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
        PacketTest.SimultaneousTests B 1 →
        PacketTest.ChainTests B →
        PacketTest.LargeFirst B →
        ∃ i : S, PacketTest.MatrixCertificate B i

theorem minimum_word_tests_iff : MinimumWordTests ↔ ChainWordTests := by
  constructor
  · intro h n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans values excess frames shared motion simultaneous chains
    by_cases t : PacketTest.LargeFirst B
    · exact h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
        packets quotients triangles fans values excess frames shared motion simultaneous chains t
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have detection := PacketTest.detect_minimum ok (by omega) (by omega) irr t
    exact ⟨⟨x,hx⟩,(PacketTest.matrix_certificate_iff B ok (by omega) (by omega) _).mpr detection⟩
  intro h n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans values excess frames shared motion simultaneous chains _
  exact h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans values excess frames shared motion simultaneous chains

theorem minimum_boundary_iff (five : ∀ r, 3 ≤ r → PentagonTests r) :
    MinimumWordTests ↔ OrderedBoundary :=
  minimum_word_tests_iff.trans (chain_boundary_iff five)

end PathGeometry

namespace Palcoux
theorem theorem11_of_minimum_tests (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (h : MinimumWordTests) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C :=
  theorem11_of_chain_tests eg braid five (minimum_word_tests_iff.mp h) C

end Palcoux
end CatLib.Frobenius

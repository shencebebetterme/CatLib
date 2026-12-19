/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:51:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IncidenceTests
public import CatLib.FusionCategory.Frobenius.PacketUniformFaces

/-! # An exact linear criterion for the residual ordered boundary problem -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory External Disk.Cuts Boundary PathGeometry Module
open External.Chord External.Chord.Defect
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace External.Chord.PacketTest

variable {n r : ℕ} {S : Finset ℕ}
    {i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
    [FiniteDimensional ℂ B]

def MatrixCertificate (i : S) : Prop :=
  ∃ (s : FaceList n S) (t : Finset (FaceEntry r s)),
    s.card + finrank ℂ (adjustments B i) ≤ finrank ℂ B ∧
    t.card + finrank ℂ (adjustments B i) ≤ finrank ℂ B + s.card * finrank ℂ B ∧
    ∃ P : (↥t → B) →ₗ[ℂ] B ⧸ adjustments B i,
      P.comp (readings B i t) = (adjustments B i).mkQ ∧ P.comp (changes B t) = 0

theorem matrix_certificate_iff (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (i : S) :
    MatrixCertificate B i ↔ JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  rw [← word_certificate_iff B ok size hr i]
  simp only [MatrixCertificate,WordCertificate,elimination_iff]

end External.Chord.PacketTest

namespace PathGeometry

/-- A finite system of two linear identities for each remaining representation. -/
def WordTests : Prop :=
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
        ∃ i : S, PacketTest.MatrixCertificate B i

theorem WordTests.boundary (h : WordTests)
    (five : ∀ r, 3 ≤ r → PentagonTests r) : OrderedBoundary := by
  apply boundary_of_pentagons (fun r hr => pentagons_of_tests five r (by omega))
  intro n r hn hr S ok size B _ irr parity quad _ _ _ _ moves _ _ sparse large
  by_cases strict : StrictImages B
  · intro b hb
    by_contra bad
    have ne : invisible B ≠ ⊥ := by
      intro e
      have mem := (invisible_iff B b).mpr hb
      rw [e,Submodule.mem_bot] at mem
      exact bad mem
    have enough := enough_fixed B ok (by omega) (by omega) irr ne
    choose y hy using omitted B b ok (show 5 ≤ S.card by omega) hb
    have counter : WindowWitness B b y := ⟨by omega,ok,by omega,irr,hb,bad,hy⟩
    have splits := strict_splits counter
    have images := neighbor_images counter size
    have triangles := PacketTest.triangle_tests counter
    have fans := PacketTest.fan_tests B counter
    have packets := PacketTest.necessary counter
    have quotients := PacketTest.enough_quotients counter
    have values := PacketTest.strict_values B ok (by omega) (by omega) irr ne
    have frames := PacketTest.has_frames counter
    have shared := PacketTest.has_matched B counter
    have excess := PacketTest.EnoughFrames.tail B ok (PacketTest.HasFrames.enough B frames)
    obtain ⟨i,test⟩ :=
      h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
        packets quotients triangles fans values excess frames shared
    exact bad ((PacketTest.matrix_certificate_iff B ok (by omega) (by omega) i).mp test b hb)
  exact matrix_detection B ok (by omega) (by omega) irr strict

theorem word_tests_iff (five : ∀ r, 3 ≤ r → PentagonTests r) :
    WordTests ↔ OrderedBoundary := by
  refine ⟨fun h => h.boundary five,?_⟩
  intro boundary n r hn hr S ok size B _ irr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let i : S := ⟨x,hx⟩
  exact ⟨i,(PacketTest.matrix_certificate_iff B ok (by omega) (by omega) i).mpr
    ((boundary n r (by omega)).faces ok (by omega) _ B rfl inferInstance)⟩

end PathGeometry

namespace Palcoux
theorem theorem11_of_word_certificates (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (h : WordTests) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C := by
  have inj := h.boundary five
  have pure := (pureBraids_iff_remaining_centers inj).mpr braid
  exact intrinsic_iff.mpr (divisibility_of_proposition41
    (proposition41_of_pentagons eg pure.modular (pentagons_of_tests five) inj) C)

end Palcoux
end CatLib.Frobenius

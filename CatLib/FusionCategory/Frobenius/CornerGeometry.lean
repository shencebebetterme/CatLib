/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:11:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeEars
public import CatLib.FusionCategory.Frobenius.OrderedTests
public import CatLib.FusionCategory.Frobenius.RemainingCenters
public import CatLib.FusionCategory.Frobenius.IntrinsicStatement
public import CatLib.FusionCategory.Frobenius.SmallBraids

/-! # Theorem 1.1 from restriction-compatible representatives on three components -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory External Disk.Cuts Boundary PathGeometry Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace PathGeometry
variable {n r : ℕ} {S : Finset ℕ}

/-- The geometric data at a corner. The chart and component groups
may have kernels in their maps to the ordered moving group. -/
def Corner.Realized (c : Corner S) (ok : S ⊆ Finset.Icc 1 n)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (Z : Fin 3 → Type)
    (_ : ∀ j, TopologicalSpace (Z j)) (_ : ∀ j, PathConnectedSpace (Z j))
    (T : Transport X (orderedMoving (n := n) r 1 S))
    (f : ∀ j, C(Z j,X)) (z : ∀ j, Z j),
    (∀ j, j ≠ 0 → Meets T f z j) ∧
    (∀ j, ((T.pull (f j)).loops (z j)).range = (c.face ok j).cut r) ∧
    Nonempty (Representatives T B f)

/-- The three restriction maps themselves are jointly injective.
The other faces play no role. -/
theorem Corner.joint (c : Corner S) (ok : S ⊆ Finset.Icc 1 n)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) (h : c.Realized ok B) :
    JointOn (fun j => ((c.face ok j).cut r).subtype) B := by
  obtain ⟨X,tx,Z,tz,pz,T,f,z,meet,im,⟨s⟩⟩ := h
  let D : ThreeCuts T f z :=
    ⟨c.mark,meet,fun k i j ij hi hj => by rw [im]; exact c.contains ok k i j ij hi hj,
      fun k => ⟨c.face ok k,(im k).le⟩⟩
  intro b hb
  have localEq (j) : TrivialAlong b ((T.pull (f j)).loops (z j)) := by
    obtain ⟨v,hv⟩ := hb j
    exact ⟨v,fun g => hv ⟨_,(im j).le ⟨g,rfl⟩⟩⟩
  obtain ⟨v,hv⟩ := descend T B f (f 0 (z 0)) z s b localEq
  exact Chord.global_of_edges B b v fun i j ij => hv ⟨_,D.generated i j ij⟩

/-- Only the higher-rank irreducibles left after the algebraic tests.
The three components can depend on the representation. -/
def CornerCharts : Prop :=
  ∀ (n r : ℕ), 6 ≤ n → 3 ≤ r →
    ∀ (S : Finset ℕ) (ok : S ⊆ Finset.Icc 1 n), 6 ≤ S.card →
      ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
        B.ρ.IsIrreducible → 3*S.card + S.card%2 ≤ finrank ℂ B + 11 →
        Chord.quadraticRank S.card ≤ finrank ℂ B →
        Chord.MovesNeighbors B.ρ → Chord.SparseFans B.ρ → Chord.LargeNeighbors B.ρ →
        ∃ c : Corner S, c.Realized ok B

theorem CornerCharts.boundary (charts : CornerCharts)
    (five : ∀ r, 3 ≤ r → PentagonTests r) : OrderedBoundary := by
  apply boundary_of_pentagons (fun r hr => pentagons_of_tests five r (by omega))
  intro n r hn hr S ok size B _ irr parity quad _ _ _ _ moves _ _ sparse large
  obtain ⟨c,h⟩ := charts n r hn hr S ok size B irr parity quad moves sparse large
  exact fun b hb => c.joint ok B h b (fun j => hb (c.face ok j))

end PathGeometry

namespace Palcoux
/-- All clauses of Theorem 1.1, conditional on configuration integrality,
the residual braid splitting and pentagon tests, and the three charts. -/
theorem theorem11_of_corners (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (charts : CornerCharts) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C := by
  have inj := charts.boundary five
  have pure := (pureBraids_iff_remaining_centers inj).mpr braid
  exact intrinsic_iff.mpr (divisibility_of_proposition41
    (proposition41_of_pentagons eg pure.modular (pentagons_of_tests five) inj) C)
end Palcoux
end CatLib.Frobenius

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Topology/EilenbergMacLane.
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup

/-! # Eilenberg–Mac Lane spaces in degree one -/

@[expose] public section

open scoped Topology

namespace CatLib

/-- A path connected space with fundamental group isomorphic to `G` and
vanishing higher homotopy groups at every base point. This follows the
convention of Aschenbrenner, Friedl and Wilton, *3-Manifold Groups*, p. 32. -/
def IsEilenbergMacLaneOne (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ x : X, Nonempty (FundamentalGroup X x ≃* G) ∧ ∀ n ≥ 2, Subsingleton (π_ n X x)

theorem IsEilenbergMacLaneOne.of_basepoint {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    (e : FundamentalGroup X x ≃* G)
    (h : ∀ y : X, ∀ n ≥ 2, Subsingleton (π_ n X y)) : IsEilenbergMacLaneOne G X :=
  ⟨inferInstance, fun y =>
    ⟨⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).trans e⟩, h y⟩⟩

end CatLib

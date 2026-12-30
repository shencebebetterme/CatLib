/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:19:58 +08:00
-/
import CatLib.FusionCategory.Frobenius.RegularTwist
import CatLib.FusionCategory.Frobenius.TorsionCover
import CatLib.FusionCategory.Frobenius.VectorPlace
import CatLib.FusionCategory.Frobenius.WildResidues
import Lean.Util.CollectAxioms

/-! Regression tests for the finite-cover argument at omitted places. -/

open Module CatLib.Frobenius.External.Companion

variable {G F V : Type} [Group G] [Group F] [Finite F] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : G →* F) (ρ τ : Representation ℂ G V) (I : Subgroup G)

example (h : ∀ g ∈ I, f g = 1 → ρ g = 1)
    (e : finrank ℂ (regularTwist.fixed f ρ I) = finrank ℂ (regularTwist.fixed f τ I)) :
    ∀ g ∈ I, f g = 1 → τ g = 1 :=
  (regularTwist.rank_eq f τ I).mp (e.symm.trans ((regularTwist.rank_eq f ρ I).mpr h))

example [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] {L : Type} [NormedField L] [CharZero L]
    {κ : ℂ ≃+* L} (c : PlaceContinuous κ.toRingHom ρ) {r : ℕ} (hr : 0 < r) :
    ∃ N : OpenNormalSubgroup G, ∀ g, ρ (g^r) = 1 → (g ∈ N ↔ ρ g = 1) := by
  obtain ⟨N,s,h⟩ := PlaceContinuous.torsion_cover (κ := κ) c hr
  exact ⟨N,fun g hg => ⟨fun x => h _ x hg,s g⟩⟩

open Lean in
run_cmd do
  for name in [``regularTwist.rank_eq, ``regularTwist.trace, ``regularTwist.compare,
      ``regularTwist.pure, ``regularTwist.cont, ``matrixPlace.inertia_rank,
      ``PlaceContinuous.torsion_cover, ``prime_power_trivial,
      ``NormalInclusion.wild_eigenvector, ``NormalInclusion.wild_vanish,
      ``FrobeniusMap.exclude_wild] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

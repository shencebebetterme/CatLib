/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:45:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketEliminate

public import Mathlib.RingTheory.Polynomial.Basic

/-! # A uniform finite subset of polynomial tests -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- The chosen tests depend only on the polynomials, independently of
the values assigned to the indeterminates. -/
theorem select_polynomials {I R J : Type} [CommRing R] [IsNoetherianRing R]
    (p : I → J → R) :
    ∃ t : Finset I, ∀ (f : R →+* ℂ), (∀ i ∈ t, ∀ j, f (p i j) = 0) →
      ∀ i j, f (p i j) = 0 := by
  let L : I → Ideal R := fun i => Ideal.span (Set.range (p i))
  have fg : (⨆ i, L i).FG := IsNoetherian.noetherian _
  obtain ⟨t,ht⟩ := ((Submodule.fg_iff_compact _).mp fg).exists_finset_of_le_iSup L le_rfl
  refine ⟨t,fun f h i j => ?_⟩
  have sub : (⨆ k ∈ t, L k) ≤ RingHom.ker f := by
    apply iSup_le
    intro k
    apply iSup_le
    intro hk
    apply Ideal.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact h k hk u
  have hit : p i j ∈ L i := Ideal.subset_span (Set.mem_range_self _)
  exact (ht.trans sub) ((le_iSup L i) hit)


end CatLib.Frobenius.External.Chord.PacketTest

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:09:27 +08:00
-/
module

public import CatLib.GroupTheory.CohomologyMap
public import CatLib.GroupTheory.FourCocycle

/-! # Pullback of the scalar four-cocycle class -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
universe u

variable {G H : Type u} [Group G] [Group H] {A : Type u} [CommGroup A] {ω : G → G → G → G → A}

/-- Restriction of a four-cocycle through a homomorphism. -/
theorem IsFourCocycle.comap (h : IsFourCocycle ω) (f : H →* G) :
    IsFourCocycle (fun a b c d => ω (f a) (f b) (f c) (f d)) := by
  intro a b c d e
  simpa only [map_mul] using h (f a) (f b) (f c) (f d) (f e)

theorem IsFourCocycle.pullback_class (h : IsFourCocycle ω) (f : H →* G) :
    scalarPullback A f 4 h.cohomologyClass = (h.comap f).cohomologyClass :=
  cohomology_map_cycle f _ ((d₄_zero_iff _).mpr h) ((d₄_zero_iff _).mpr (h.comap f)) (fun _ => rfl)

end CatLib

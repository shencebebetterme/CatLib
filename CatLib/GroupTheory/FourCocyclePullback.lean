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

/-- Restriction of a four-cocycle through a homomorphism. -/
theorem IsFourCocycle.comap {G H A : Type*} [Group G] [Group H] [CommGroup A]
    {ω : G → G → G → G → A} (h : IsFourCocycle ω) (f : H →* G) :
    IsFourCocycle (fun a b c d => ω (f a) (f b) (f c) (f d)) := by
  intro a b c d e
  simpa only [map_mul] using h (f a) (f b) (f c) (f d) (f e)

/-- Change the coefficients of a four-cocycle by a homomorphism. -/
theorem IsFourCocycle.map {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    {ω : G → G → G → G → A} (h : IsFourCocycle ω) (f : A →* B) :
    IsFourCocycle (fun a b c d => f (ω a b c d)) := by
  intro a b c d e
  simpa only [map_mul] using congrArg f (h a b c d e)

variable {G H : Type u} [Group G] [Group H] {A : Type u} [CommGroup A] {ω : G → G → G → G → A}

theorem IsFourCocycle.pullback_class (h : IsFourCocycle ω) (f : H →* G) :
    scalarPullback A f 4 h.cohomologyClass = (h.comap f).cohomologyClass :=
  cohomology_map_cycle f _ ((d₄_zero_iff _).mpr h) ((d₄_zero_iff _).mpr (h.comap f)) (fun _ => rfl)

end CatLib

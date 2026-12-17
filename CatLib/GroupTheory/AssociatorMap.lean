/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 04:05:43 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCohomology

/-! # Changing the coefficient group of an associator

A homomorphism `f : A →* B` preserves the pentagon and carries
trivializations of `ω` to trivializations of `f ∘ ω`.
-/

@[expose] public section
namespace CatLib

/-- Applying a homomorphism to the values of `ω` preserves the pentagon. -/
theorem IsAssociatorCocycle.map {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    {ω : G → G → G → A} (h : IsAssociatorCocycle ω) (f : A →* B) :
    IsAssociatorCocycle (fun a b c => f (ω a b c)) := by
  intro a b c d
  simpa only [map_mul] using congrArg f (h a b c d)

universe u
variable {G A B : Type u} [Group G] [CommGroup A] [CommGroup B] {ω : G → G → G → A}

/-- A trivial associator class remains trivial after a change of coefficients
A → B, by applying the same map to a trivializing two-cochain. -/
theorem IsAssociatorCocycle.map_class_eq_zero (h : IsAssociatorCocycle ω) (f : A →* B)
    (zero : h.cohomologyClass = 0) : (h.map f).cohomologyClass = 0 := by
  have a : IsAssociatorCocycle (fun _ _ _ : G => (1 : A)) := by intro a b c d; simp
  have b : IsAssociatorCocycle (fun _ _ _ : G => (1 : B)) := by intro a b c d; simp
  obtain ⟨j,w⟩ := (h.cohomologyClass_eq_iff a).mp (zero.trans (cohomologyClass_one a).symm)
  rw [← cohomologyClass_one b,(h.map f).cohomologyClass_eq_iff b]
  refine ⟨fun x y => f (j x y),fun x y z => ?_⟩
  simpa only [associatorCoboundary,map_mul,map_div,map_one] using congrArg f (w x y z)

end CatLib

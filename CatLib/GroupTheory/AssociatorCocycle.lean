/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:26 +08:00
-/
module

public import Mathlib.Algebra.Group.Basic

/-! # Multiplicative three-cocycles -/

@[expose] public section

namespace CatLib

/-- The associator scalars `ω` for a grading group `G` and an abelian coefficient
group `A` satisfy this multiplicative cocycle equation exactly when the pentagon commutes. -/
def IsAssociatorCocycle {G A : Type*} [Group G] [CommGroup A] (ω : G → G → G → A) : Prop :=
  ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d

/-- With middle degree one, the associator scalar compensates for the two unit scalars.
This identity applies also to a cocycle that is not normalized. -/
theorem IsAssociatorCocycle.unit_scalars {G A : Type*} [Group G] [CommGroup A]
    {ω : G → G → G → A} (hω : IsAssociatorCocycle ω) (a c : G) :
    ω a 1 c * (ω 1 1 c)⁻¹ = ω a 1 1 := by
  have h := hω a 1 1 c
  simp only [mul_one, one_mul] at h
  have h' : ω a 1 c = ω a 1 1 * ω 1 1 c :=
    mul_left_cancel (a := ω a 1 c) (h.trans (by ac_rfl))
  rw [h', mul_inv_cancel_right]

end CatLib

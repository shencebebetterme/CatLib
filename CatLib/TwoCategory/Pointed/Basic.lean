/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:36:04 +08:00
-/
module

public import CatLib.GroupTheory.FourCocycle

/-! # Unit constraints for scalar pentagonators

The cocycle law is `CatLib.IsFourCocycle`. Normalization is a separate
condition so that cochain computations may also use unnormalized gauges.
-/

@[expose] public section
namespace CatLib.TwoCategory.Pointed

variable {G A : Type*} [Group G] [CommGroup A]

/-- A four-cochain is normalized if inserting any identity gives the trivial scalar. -/
structure Normalized (π : G → G → G → G → A) : Prop where
  one_left (a b c : G) : π 1 a b c = 1
  one_second (a b c : G) : π a 1 b c = 1
  one_third (a b c : G) : π a b 1 c = 1
  one_right (a b c : G) : π a b c 1 = 1

theorem normalized_one : Normalized (fun _ _ _ _ : G => (1 : A)) :=
  ⟨by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

theorem trivial_four : IsFourCocycle (fun _ _ _ _ : G => (1 : A)) :=
  fun _ _ _ _ _ => rfl

/-- Pullback along a homomorphism, in particular a subgroup inclusion. -/
theorem Normalized.pullback {H : Type*} [Group H] {π : G → G → G → G → A}
    (n : Normalized π) (f : H →* G) :
    Normalized (fun a b c d => π (f a) (f b) (f c) (f d)) := by
  constructor <;> intros <;> simp only [map_one, n.one_left, n.one_second, n.one_third, n.one_right]

end CatLib.TwoCategory.Pointed

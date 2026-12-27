/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:06:02 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCoboundary
public import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

@[expose] public section

/-! # The prism of a multiplicative three-cocycle

For two functors related by a natural transformation, the three
tetrahedra in the prism over a triangle give a gauge between the
restricted cocycles. This covers both conjugation of a group and the
inclusions into a cylinder.
-/

namespace CatLib
open CategoryTheory
universe v u t r
variable {G : Type u} [Group G] {A : Type t} [CommGroup A]

/-- A three-cocycle with constant coefficients on a category. -/
structure CategoryThreeCocycle (I : Type*) [Category* I] (A : Type*) [CommGroup A] where
  app {a b c d : I} : (a ⟶ b) → (b ⟶ c) → (c ⟶ d) → A
  closed {a b c d e : I} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ e) :
    app (f ≫ g) h k * app f g (h ≫ k) =
      app f g h * app f (g ≫ h) k * app g h k

namespace CategoryThreeCocycle
variable {I : Type r} [Category.{v} I] (z : CategoryThreeCocycle I A)
local notation "J" => SingleObj Gᵐᵒᵖ
local notation "s" => SingleObj.star Gᵐᵒᵖ

/-- Degree in path order. -/
abbrev arrow (x : G) : s ⟶ s := MulOpposite.op x

theorem arrow_comp (x y : G) : arrow x ≫ arrow y = arrow (x*y) := rfl

def restrict (F : J ⥤ I) (a b c : G) :=
  z.app (F.map (arrow a)) (F.map (arrow b)) (F.map (arrow c))

theorem isCocycle (F : J ⥤ I) : IsAssociatorCocycle (z.restrict F) := by
  intro a b c d
  have e := z.closed (F.map (arrow a)) (F.map (arrow b)) (F.map (arrow c)) (F.map (arrow d))
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp] at e
  exact e

variable {F F' : SingleObj Gᵐᵒᵖ ⥤ I}

/-- The product over the three tetrahedra, with alternating orientations. -/
def prism (η : F ⟶ F') (a b : G) : A :=
  z.app (F.map (arrow a)) (F.map (arrow b)) (η.app s) *
  z.app (η.app s) (F'.map (arrow a)) (F'.map (arrow b)) /
  z.app (F.map (arrow a)) (η.app s) (F'.map (arrow b))

private abbrev w {a b c d : I} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :=
  Additive.ofMul (z.app f g h)

private theorem pentagon {a b c d e : I} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ e) :
    z.w (f ≫ g) h k + z.w f g (h ≫ k) =
      z.w f g h + z.w f (g ≫ h) k + z.w g h k := z.closed f g h k

theorem gauge (η : F ⟶ F') :
    IsAssociatorGauge (z.restrict F') (z.restrict F) (z.prism η) := by
  intro a b c
  have p := z.pentagon (F.map (arrow a)) (F.map (arrow b)) (F.map (arrow c)) (η.app s)
  have q := z.pentagon (F.map (arrow a)) (F.map (arrow b)) (η.app s) (F'.map (arrow c))
  have r := z.pentagon (F.map (arrow a)) (η.app s) (F'.map (arrow b)) (F'.map (arrow c))
  have t := z.pentagon (η.app s) (F'.map (arrow a)) (F'.map (arrow b)) (F'.map (arrow c))
  rw [← η.naturality] at q
  rw [← η.naturality] at r
  rw [← η.naturality] at t
  simp only [← Functor.map_comp, arrow_comp, w] at p q r t
  apply Additive.ofMul.injective
  simp only [restrict, prism, associatorCoboundary, ofMul_mul, ofMul_div]
  linear_combination (norm := abel) p - q + r - t

end CategoryThreeCocycle

/-- Group three-cocycles as cocycles on the one-object category. -/
def IsAssociatorCocycle.category {z : G → G → G → A} (h : IsAssociatorCocycle z) :
    CategoryThreeCocycle (SingleObj Gᵐᵒᵖ) A where
  app f g l := z (MulOpposite.unop (f : Gᵐᵒᵖ)) (MulOpposite.unop (g : Gᵐᵒᵖ))
    (MulOpposite.unop (l : Gᵐᵒᵖ))
  closed _ _ _ _ := h _ _ _ _

end CatLib

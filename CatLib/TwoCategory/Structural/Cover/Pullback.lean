/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:15:52 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Transgression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # The transgression on a two-sided action groupoid

Given two degree maps `l,r : K →* G`, act by `g ↦ l(x)⁻¹ g r(x)`.
Transporting a four-cocycle along this action gives a relative cochain.
Its boundary is the ratio of the pullbacks along the two endpoints.
Trivializations at the endpoints therefore yield an honest groupoid
three-cocycle. Compare Décoppet–Yu, §3.2, Remark 3.2.3. The maps need
not be injective, so the same construction applies to finite covers.
-/

@[expose] public section
namespace CatLib.TwoCategory.Structural.Span
open Pointed
variable {K G A : Type*} [Group K] [Group G] [CommGroup A]
    (l r : K →* G) (π : G → G → G → G → A)

/-- The target of the arrow `(g,x)`. -/
def target (g : G) (x : K) := (l x)⁻¹ * g * r x

theorem slide (g : G) (x : K) : l x * target l r g x = g * r x := by
  simp [target, ← mul_assoc]

theorem twice (g : G) (x y : K) :
    target l r (target l r g x) y = target l r g (x*y) := by
  simp [target, mul_assoc]

/-- Alternating insertion with left edges preceding the insertion and
right edges following it. -/
def prism (g : G) (x y z : K) : A :=
  π g (r x) (r y) (r z) * π (l x) (l y) (target l r g (x*y)) (r z) /
    (π (l x) (target l r g x) (r y) (r z) * π (l x) (l y) (l z) (target l r g (x*y*z)))

/-- The two boundary terms left by the five insertions into the bar equation. -/
theorem relative (h : IsFourCocycle π) (g : G) (x y z t : K) :
    prism l r π g (x*y) z t * prism l r π g x y (z*t) * π (r x) (r y) (r z) (r t) =
      prism l r π g x y z * prism l r π g x (y*z) t *
        prism l r π (target l r g x) y z t * π (l x) (l y) (l z) (l t) := by
  let a := target l r g x
  let b := target l r a y
  let c := target l r b z
  let d := target l r c t
  have p := congrArg Additive.ofMul (h g (r x) (r y) (r z) (r t))
  have q := congrArg Additive.ofMul (h (l x) a (r y) (r z) (r t))
  have s := congrArg Additive.ofMul (h (l x) (l y) b (r z) (r t))
  have u := congrArg Additive.ofMul (h (l x) (l y) (l z) c (r t))
  have v := congrArg Additive.ofMul (h (l x) (l y) (l z) (l t) d)
  rw [show l x * a = _ from slide l r g x] at q
  rw [show l y * b = _ from slide l r a y] at s
  rw [show l z * c = _ from slide l r b z] at u
  rw [show l t * d = _ from slide l r c t] at v
  apply Additive.ofMul.injective
  simp only [a, b, c, d, prism, twice, map_mul, mul_assoc, ofMul_mul, ofMul_div] at p q s u v ⊢
  linear_combination (norm := abel) p - q + s - u + v

variable (j k : K → K → K → A)

/-- Correct the prism by the two endpoint primitives. -/
def weight (g : G) (x y z : K) : A := prism l r π g x y z * j x y z / k x y z

theorem cocycle
    (h : IsFourCocycle π)
    (hj : ∀ a b c d, π (l a) (l b) (l c) (l d) = fourCoboundary j a b c d)
    (hk : ∀ a b c d, π (r a) (r b) (r c) (r d) = fourCoboundary k a b c d)
    (g : G) (x y z t : K) :
    weight l r π j k g (x*y) z t * weight l r π j k g x y (z*t) =
      weight l r π j k g x y z * weight l r π j k g x (y*z) t *
        weight l r π j k (target l r g x) y z t := by
  have e := congrArg Additive.ofMul (relative l r π h g x y z t)
  rw [hj, hk] at e
  apply Additive.ofMul.injective
  simp only [fourCoboundary, weight, ofMul_mul, ofMul_div] at e ⊢
  linear_combination (norm := abel) e

/-- Restriction to any isotropy group of the two-sided action. -/
theorem stabilizer {S : Type*} [Group S] (f : S →* K)
    (h : IsFourCocycle π)
    (hj : ∀ a b c d, π (l a) (l b) (l c) (l d) = fourCoboundary j a b c d)
    (hk : ∀ a b c d, π (r a) (r b) (r c) (r d) = fourCoboundary k a b c d)
    (g : G) (e : ∀ x, target l r g (f x) = g) :
    IsAssociatorCocycle (fun x y z => weight l r π j k g (f x) (f y) (f z)) := by
  intro x y z t
  simpa only [map_mul, e] using cocycle l r π j k h hj hk g (f x) (f y) (f z) (f t)

/-- At the identity flux, equal endpoint degrees cancel all the insertions. -/
theorem identity {S : Type*} [Group S] (f : S →* K)
    (e : ∀ x, l (f x) = r (f x)) (n : Normalized π) (x y z : S) :
    weight l r π j k 1 (f x) (f y) (f z) = j (f x) (f y) (f z) / k (f x) (f y) (f z) := by
  have fixed (u : S) : target l r 1 (f u) = 1 := by simp [target, e]
  simp only [weight, prism, ← map_mul f, fixed, n.one_left, n.one_second,
    n.one_third, n.one_right, mul_one, div_one, one_mul]

theorem diagonal (g x y z : G) :
    prism (MonoidHom.id G) (MonoidHom.id G) π g x y z = loop π g x y z := by
  simp [prism, loop, target, rightConjugation, mul_assoc]

end CatLib.TwoCategory.Structural.Span

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:29:44 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # The two stabilizer multipliers in Natale, Lemmas 3.3 and 3.5

Here ω denotes the cocycle in the paper. The associator of the category
of graded vector spaces is its inverse.
-/

@[expose] public section
namespace CatLib.Natale
variable {G A : Type*} [Group G] [CommGroup A] (ω : G → G → G → A)

def boundary (f : G → A) (x y : G) := f x * f y / f (x*y)

def inverseScalar (g x : G) :=
  ω g (rightConjugation g x) (rightConjugation g x)⁻¹

def printedScalar (g x : G) :=
  ω (x*g) (rightConjugation g x) (rightConjugation g x)⁻¹

def correction (g x : G) := printedScalar ω g x / inverseScalar ω g x

/-- The two fractions in Lemma 3.3, without the cochains ψ, ξ or du. -/
def fractions (g x y : G) : A :=
  let a := rightConjugation g x
  let b := rightConjugation g y
  ω x y g * ω x (y*g) b⁻¹ / ω (x*y*g) b⁻¹ a⁻¹ *
    (ω b b⁻¹ a⁻¹ / ω a b (b⁻¹*a⁻¹))

/-- The printed multiplier, evaluated at a pair whose ψ and ξ values are p and q. -/
def printed (g x y : G) (p q : A) :=
  p / q * fractions ω g x y * boundary (printedScalar ω g) x y

def multiplier (g x y : G) (p q : A) := p / q * conjugationCochain ω g x y

variable {ω} (h : IsAssociatorCocycle ω) (hn : IsNormalizedAssociator ω)

private abbrev W (x y z : G) : Additive A := Additive.ofMul (ω x y z)
local notation "w" => W (ω := ω)
include h in
private theorem pentagon (a b c d : G) :
    w (a*b) c d + w a b (c*d) = w a b c + w a (b*c) d + w b c d := h a b c d

include h hn

/-- The identity in the proof of Lemma 3.5 after pulling back along conjugation. -/
theorem fractions_eq (g x y : G) :
    fractions ω g x y * boundary (inverseScalar ω g) x y =
      conjugationCochain ω g x y := by
  let a := rightConjugation g x
  let b := rightConjugation g y
  have p := pentagon h x g b b⁻¹
  have q := pentagon h (x*g) b b⁻¹ a⁻¹
  have r := pentagon h g a b (b⁻¹*a⁻¹)
  have ex : g*a = x*g := by simp [a,← mul_assoc]
  have ey : g*b = y*g := by simp [b,← mul_assoc]
  have exy : x*g*b = x*y*g := by rw [mul_assoc,ey,mul_assoc]
  rw [ey, mul_inv_cancel] at p
  rw [exy, mul_inv_cancel] at q
  rw [ex, mul_inv_cancel_left] at r
  have u : w x g 1 = 0 := congrArg Additive.ofMul (hn.right x g)
  have v : w (x*g) 1 a⁻¹ = 0 := congrArg Additive.ofMul (hn.middle (x*g) a⁻¹)
  rw [u] at p
  rw [v] at q
  apply Additive.ofMul.injective
  simp only [fractions, inverseScalar, boundary, conjugationCochain, map_mul,
    mul_inv_rev, ofMul_mul, ofMul_div]
  unfold W at p q r
  dsimp only [a,b] at p q r
  linear_combination (norm := abel) -p - q + r

/-- The printed formula and the direct action multiplier differ by an explicit
coboundary. Thus the cohomology comparison survives the change of scalar. -/
theorem printed_eq (g x y : G) (p q : A) :
    printed ω g x y p q =
      multiplier ω g x y p q * boundary (correction ω g) x y := by
  rw [printed, multiplier, ← fractions_eq h hn]
  apply Additive.ofMul.injective
  simp only [boundary, correction, ofMul_mul, ofMul_div]
  abel

end CatLib.Natale

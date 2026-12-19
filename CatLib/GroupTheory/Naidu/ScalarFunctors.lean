/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:52:43 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.CosetData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Character coordinates of scalar module functors -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

namespace Data
variable (t : Data π q ω θ) (u : Section π) (s : Section q)

/-- The scalar function of a simple functor in the gauge trivial along u. -/
abbrev ζ := (t.normalized u).γ

/-- A section of the dual extension gives the family (18). -/
def η (x : K) : K → G → A := t.ζ u (s.rep x)

theorem eta_relation (x y : K) (g h : G) :
    t.η u s x y g * t.η u s x (y * π g) h / t.η u s x y (g*h) =
      t.μ (x*y) g h / t.μ y g h := by
  have e := (t.normalized u).functorLaw (s.rep x) y g h
  rw [s.proj] at e
  exact e

/-- The cochain (19), before restriction to the stabilizer. -/
def tildeν (x z y : K) (g : G) : A :=
  t.η u s x (z*y) g * t.η u s z y g / t.η u s (x*z) y g

theorem tildeν_cocycle (x z y : K) (g h : G) :
    t.tildeν u s x z y g * t.tildeν u s x z (y * π g) h = t.tildeν u s x z y (g*h) := by
  have a := congrArg Additive.ofMul (t.eta_relation u s x (z*y) g h)
  have b := congrArg Additive.ofMul (t.eta_relation u s z y g h)
  have c := congrArg Additive.ofMul (t.eta_relation u s (x*z) y g h)
  apply Additive.ofMul.injective
  simp only [tildeν,ofMul_mul,ofMul_div,mul_assoc] at a b c ⊢
  linear_combination (norm := abel) a + b - c

theorem tildeν_product (x y z v : K) (g : G) :
    t.tildeν u s x y (z*v) g * t.tildeν u s (x*y) z v g =
      t.tildeν u s x (y*z) v g * t.tildeν u s y z v g := by
  apply Additive.ofMul.injective
  simp only [tildeν,ofMul_mul,ofMul_div,mul_assoc]
  abel

/-- Restriction of a groupoid cocycle to the stabilizer at 1. -/
def restrict (π : G →* K) (c : K → G → A)
    (h : ∀ y g l, c y g * c (y * π g) l = c y (g*l)) : π.ker →* A where
  toFun z := c 1 z.val
  map_one' := by
    have e := h 1 1 1
    simp only [map_one,mul_one] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)
  map_mul' x y := by
    have e := h 1 x.val y.val
    rw [show π x.val = 1 from x.property,mul_one] at e
    exact e.symm

/-- The factor set in Corollary 4.3. -/
def ν (x y : K) : π.ker →* A :=
  restrict π (t.tildeν u s x y) (t.tildeν_cocycle u s x y)

def quotient (b : B) (y : K) (g : G) := t.ζ u b y g / t.η u s (q b) y g

theorem quotient_cocycle (b : B) (y : K) (g h : G) :
    t.quotient u s b y g * t.quotient u s b (y * π g) h = t.quotient u s b y (g*h) := by
  have e : t.ζ u b y g * t.ζ u b (y * π g) h / t.ζ u b y (g*h) =
      t.η u s (q b) y g * t.η u s (q b) (y * π g) h / t.η u s (q b) y (g*h) :=
    ((t.normalized u).functorLaw b y g h).trans (t.eta_relation u s (q b) y g h).symm
  rw [quotient,quotient,quotient,div_mul_div_comm]
  exact (div_eq_div_iff_mul_eq_mul).mpr (div_eq_div_iff_mul_eq_mul.mp e |>.trans (mul_comm _ _))

/-- The character coordinate θₓ of (22). -/
def ρ (b : B) : π.ker →* A :=
  restrict π (t.quotient u s b) (t.quotient_cocycle u s b)

theorem rho_apply (b : B) (h : π.ker) :
    t.ρ u s b h = t.γ b 1 h.val / t.γ (s.rep (q b)) 1 h.val := by
  change (t.normalized u).γ b 1 h.val / (t.normalized u).γ _ 1 h.val = _
  rw [normalized_ker,normalized_ker]

/-- Explicit inverse of the restriction in (22). -/
theorem zeta_formula (b : B) (y : K) (g : G) :
    t.ζ u b y g = t.η u s (q b) y g * t.ρ u s b (u.κ y g) := by
  have r (v : K) : t.quotient u s b 1 (u.rep v) = 1 := by
    simp only [quotient,η,ζ,normalized_rep,div_one]
  have e := t.quotient_cocycle u s b 1 (u.rep y) g
  rw [u.proj,one_mul,r,one_mul,← u.decompose y g,← t.quotient_cocycle,
    show π (u.κ y g).val = 1 from (u.κ y g).property,mul_one,r,mul_one] at e
  rw [mul_comm]
  exact (div_eq_iff_eq_mul.mp e)

end Data

end CatLib.Naidu

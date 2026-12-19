/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:17:15 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Labels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Naidu’s formulas as a test on group cochains alone -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

/-- An input for the coset formulas uses only G, its quotient, and ω.
Normalize the cochains of (18) on the section and at the identity. -/
structure Input (u : Section π) (ω : G → G → G → A) where
  μ : K → G → G → A
  η : K → K → G → A
  moduleLaw (y : K) (g i j : G) :
    μ (y*π g) i j * μ y g (i*j) = ω g i j * (μ y (g*i) j * μ y g i)
  relation (x y : K) (g i : G) :
    η x y g * η x (y * π g) i / η x y (g*i) = μ (x*y) g i / μ y g i
  norm (x y : K) : η x 1 (u.rep y) = 1
  unit (y : K) (g : G) : η 1 y g = 1

variable {u : Section π}

namespace Input
variable (m : Input u ω)

theorem constant (x : K) : m.μ x 1 1 = m.μ 1 1 1 := by
  have p := m.relation x 1 1 1
  have e := m.norm x 1
  rw [u.unit] at e
  simp only [map_one,mul_one,e,one_div,inv_one] at p
  exact div_eq_one.mp p.symm

def tildeν (x z y : K) (g : G) : A :=
  m.η x (z*y) g * m.η z y g / m.η (x*z) y g

theorem cocycle (x z y : K) (g i : G) :
    m.tildeν x z y g * m.tildeν x z (y * π g) i = m.tildeν x z y (g*i) := by
  have a := congrArg Additive.ofMul (m.relation x (z*y) g i)
  have b := congrArg Additive.ofMul (m.relation z y g i)
  have c := congrArg Additive.ofMul (m.relation (x*z) y g i)
  apply Additive.ofMul.injective
  simp only [tildeν,ofMul_mul,ofMul_div,mul_assoc] at a b c ⊢
  linear_combination (norm := abel) a + b - c

def ν (x y : K) : π.ker →* A := Data.restrict π (m.tildeν x y) (m.cocycle x y)

def multiply (x y : (π.ker →* A) × K) : (π.ker →* A) × K :=
  (m.ν x.2 y.2 * x.1.comp (u.conjugate y.2) * y.1,x.2*y.2)

def varpi (x y z : (π.ker →* A) × K) : A :=
  m.tildeν x.2 y.2 1 (u.rep z.2) * x.1 (u.factor y.2 z.2)

/-- A multiplicative bijection to (21) identifying the associator with
(24) up to coboundary. No categorical choices occur in the test. -/
def Presents (θ : B → B → B → A) : Prop :=
  ∃ f : B ≃ (π.ker →* A) × K, (∀ a b, f (a*b) = m.multiply (f a) (f b)) ∧
    AssociatorCohomologous θ (fun a b c => m.varpi (f a) (f b) (f c))

end Input

/-- A one-cocycle on the action groupoid trivial along a section
is determined by its restriction to the stabilizer. -/
theorem Section.unique (u : Section π) (f : K → G → A)
    (law : ∀ y g i, f y g * f (y*π g) i = f y (g*i))
    (norm : ∀ x, f 1 (u.rep x) = 1) (y : K) (g : G) :
    f y g = f 1 (u.κ y g).val := by
  have e := law 1 (u.rep y) g
  rwa [norm,one_mul,u.proj,one_mul,← u.decompose,← law,
    show π (u.κ y g).val = 1 from (u.κ y g).property,mul_one,norm,mul_one] at e

namespace Data
variable (t : Data π q ω θ) (u : Section π) (s : Section q)

theorem eta_unit (y : K) (g : G) : t.η u s 1 y g = 1 := by
  have law (x : K) (a b : G) :
      t.η u s 1 x a * t.η u s 1 (x*π a) b = t.η u s 1 x (a*b) :=
    div_eq_one.mp ((t.eta_relation u s 1 x a b).trans (by rw [one_mul,div_self']))
  rw [u.unique _ law (fun _ => t.normalized_rep u _ _) y g,η,s.unit,ζ,normalized_ker,t.gamma_one]

def input : Input u ω where
  μ := t.μ
  η := t.η u s
  moduleLaw := t.moduleLaw
  relation := t.eta_relation u s
  norm _ _ := t.normalized_rep u _ _
  unit := t.eta_unit u s

end Data

end CatLib.Naidu

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:37:51 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Basic
public import CatLib.GroupTheory.AssociatorTransgression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Loop transgression of a scalar pentagonator

Work on the entire conjugation groupoid before restricting to a flux.
The arrows out of `g` are labelled by `x` and end at `x⁻¹gx`.
On a stabilizer this gives the alternating insertion formula of
Kong, Tian and Zhou, §3.1. The additive bar differential anticommutes
with insertion in our sign convention, hence the inverse in the gauge.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
variable {G A : Type*} [Group G] [CommGroup A]

/-- Gauge group at the loop with holonomy `g`. -/
abbrev Stab (g : G) := Subgroup.centralizer ({g} : Set G)

theorem slide (x g : G) : x * rightConjugation x g = g * x := by
  simp [rightConjugation, ← mul_assoc]

theorem fixed (g : G) (x : Stab g) : rightConjugation x.val g = g :=
  mul_left_cancel ((slide _ _).trans
    (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm)

private theorem twice (x y g : G) :
    rightConjugation y (rightConjugation x g) = rightConjugation (x*y) g := by
  simp [rightConjugation, mul_assoc]

/-- Transported insertions of the initial flux. -/
def loop (π : G → G → G → G → A) (g x y z : G) : A :=
  π g x y z * π x y (rightConjugation (x*y) g) z /
    (π x (rightConjugation x g) y z * π x y z (rightConjugation (x*y*z) g))

/-- The groupoid pentagon for three composable transports followed by a fourth.
The face deleting the first edge starts at the transported flux. -/
def InertiaCocycle (τ : G → G → G → G → A) : Prop :=
  ∀ g x y z t, τ g (x*y) z t * τ g x y (z*t) =
    τ g x y z * τ g x (y*z) t * τ (rightConjugation x g) y z t

variable {π η : G → G → G → G → A}

/-- The five insertions of a loop into the four-cocycle equation cancel in pairs. -/
theorem loop_cocycle (h : IsFourCocycle π) : InertiaCocycle (loop π) := by
  intro g x y z t
  let a := rightConjugation x g
  let b := rightConjugation y a
  let c := rightConjugation z b
  let d := rightConjugation t c
  have ha : x*a = g*x := slide x g
  have hb : y*b = a*y := slide y a
  have hc : z*c = b*z := slide z b
  have hd : t*d = c*t := slide t c
  have p := congrArg Additive.ofMul (h g x y z t)
  have q := congrArg Additive.ofMul (h x a y z t)
  have r := congrArg Additive.ofMul (h x y b z t)
  have s := congrArg Additive.ofMul (h x y z c t)
  have u := congrArg Additive.ofMul (h x y z t d)
  rw [ha] at q
  rw [hb] at r
  rw [hc] at s
  rw [hd] at u
  apply Additive.ofMul.injective
  simp only [a, b, c, d, loop, twice, mul_assoc, ofMul_mul, ofMul_div] at p q r s u ⊢
  linear_combination (norm := abel) p - q + r - s + u

/-- A change of four-cochain by a coboundary induces a groupoid gauge. -/
theorem loop_coboundary (j : G → G → G → A) (g x y z : G) :
    loop (fourCoboundary j) g x y z =
      (doubleTheta j g (x*y) z * doubleTheta j g x y) /
        (doubleTheta j (rightConjugation x g) y z * doubleTheta j g x (y*z)) := by
  apply Additive.ofMul.injective
  have hb : y * rightConjugation (x*y) g = rightConjugation x g * y := by
    rw [← twice, slide]
  have hc : z * rightConjugation (x*y*z) g = rightConjugation (x*y) g * z := by
    rw [← twice, slide]
  simp only [loop, fourCoboundary, doubleTheta, slide, hb, hc, twice,
    ofMul_mul, ofMul_div]
  simp only [mul_assoc]
  abel

/-- Restriction to the automorphism group of one flux. -/
def transgress (π : G → G → G → G → A) (g : G) (x y z : Stab g) : A :=
  loop π g x y z

theorem transgress_apply (g : G) (x y z : Stab g) :
    transgress π g x y z = π g x y z * π x y g z / (π x g y z * π x y z g) := by
  unfold transgress loop
  rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, fixed, fixed, fixed]

theorem transgress_cocycle (h : IsFourCocycle π) (g : G) :
    IsAssociatorCocycle (transgress π g) := by
  intro x y z t
  simpa only [fixed, transgress, Subgroup.coe_mul] using loop_cocycle h g x.val y.val z.val t.val

theorem transgress_normalized (n : Normalized π) (g : G) :
    IsNormalizedAssociator (transgress π g) := by
  constructor <;> intros <;> simp [transgress_apply, n.one_left, n.one_second, n.one_third, n.one_right]

theorem vacuum (n : Normalized π) :
    transgress π 1 = fun _ _ _ => 1 := by
  funext x y z
  simp [transgress_apply, n.one_left, n.one_second, n.one_third, n.one_right]

theorem loop_mul (π η : G → G → G → G → A) (g x y z : G) :
    loop (π * η) g x y z = loop π g x y z * loop η g x y z := by
  apply Additive.ofMul.injective
  simp only [loop, Pi.mul_apply, ofMul_mul, ofMul_div]
  abel

/-- The explicit tensorator on a flux sector of gauge-equivalent theories. -/
theorem transgress_gauge (j : G → G → G → A)
    (e : ∀ a b c d, π a b c d = η a b c d * fourCoboundary j a b c d) (g : G) :
    IsAssociatorGauge (transgress π g) (transgress η g)
      (fun x y => (doubleTheta j g x y)⁻¹) := by
  have he : π = η * fourCoboundary j := funext fun a =>
    funext fun b => funext fun c => funext (e a b c)
  subst π
  intro x y z
  simp only [transgress, loop_mul, loop_coboundary, fixed, associatorCoboundary, Subgroup.coe_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

section Cohomology
universe u
variable {H B : Type u} [Group H] [CommGroup B]
  {ω ν : H → H → H → H → B}

/-- The induced third cohomology class depends only on the fourth class. -/
theorem transgress_congr (h : IsFourCocycle ω) (k : IsFourCocycle ν)
    (e : h.cohomologyClass = k.cohomologyClass) (g : H) :
    (transgress_cocycle h g).cohomologyClass = (transgress_cocycle k g).cohomologyClass := by
  obtain ⟨j, hj⟩ := (h.cohomologyClass_eq_iff k).mp e
  exact ((transgress_cocycle h g).cohomologyClass_eq_iff _).mpr ⟨_, transgress_gauge j hj g⟩

/-- Loop transgression on group cohomology. -/
def onClasses (g : H) (c : groupCohomology (trivialAssociatorCoefficients H B) 4) :
    groupCohomology (trivialAssociatorCoefficients (↥(Stab g)) B) 3 :=
  (transgress_cocycle (exists_fourCocycle_of_class c).choose_spec.choose g).cohomologyClass

theorem onClasses_apply (g : H) (h : IsFourCocycle ω) :
    onClasses g h.cohomologyClass = (transgress_cocycle h g).cohomologyClass :=
  transgress_congr _ _ (exists_fourCocycle_of_class h.cohomologyClass).choose_spec.choose_spec g

theorem transgress_zero (h : IsFourCocycle ω) (e : h.cohomologyClass = 0) (g : H) :
    (transgress_cocycle h g).cohomologyClass = 0 := by
  let one := trivial_four (G := H) (A := B)
  have ho : one.cohomologyClass = 0 := one.cohomologyClass_eq_zero_iff.mpr
    ⟨fun _ _ _ => 1, by intros; simp [fourCoboundary]⟩
  rw [transgress_congr h one (e.trans ho.symm) g]
  let ht : IsAssociatorCocycle (fun _ _ _ : Stab g => (1 : B)) := by
    intros x y z t
    simp
  rw [← cohomologyClass_one ht, IsAssociatorCocycle.cohomologyClass_eq_iff]
  exact ⟨fun _ _ => 1, by intros x y z; simp [transgress_apply, associatorCoboundary]⟩

end Cohomology

/-- The twice transgressed multiplier for a commuting pair, on arrows
centralizing both holonomies. -/
def torus (π : G → G → G → G → A) (g : G) (a : Stab g) (x y : Stab a) : A :=
  doubleTheta (transgress π g) a x y

theorem torus_cocycle (h : IsFourCocycle π) (g : G) (a : Stab g) (x y z : Stab a) :
    torus π g a x y * torus π g a (x*y) z = torus π g a y z * torus π g a x (y*z) :=
  doubleTheta_centralizer (transgress_cocycle h g) a x y z

end CatLib.TwoCategory.Pointed

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:16:26 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Labels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Detecting a change of coset cochain on the stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

namespace Section
variable (u : Section π)

theorem κ_mul (y : K) (g i : G) : u.κ y (g*i) = u.κ y g * u.κ (y*π g) i := by
  apply Subtype.ext
  simp only [κ,Subgroup.coe_mul,map_mul,mul_assoc]
  simp

include u in
/-- Explicit degree-two restriction argument for a transitive action.
A primitive on the stabilizer extends to a primitive on the action groupoid. -/
theorem extend_primitive (z : K → G → G → A)
    (law : ∀ y g i j, z (y*π g) i j * z y g (i*j) = z y (g*i) j * z y g i)
    (d : π.ker → A) (hd : ∀ a b : π.ker, z 1 a.val b.val = d a * d b / d (a*b)) :
    ∃ r : K → G → A, ∀ y g i, z y g i = r y g * r (y*π g) i / r y (g*i) := by
  refine ⟨fun y g => z 1 (u.rep y) g * d (u.κ y g) /
    z 1 (u.κ y g).val (u.rep (y*π g)),fun y g i => ?_⟩
  let a := u.κ y g
  let b := u.κ (y*π g) i
  have p := law 1 (u.rep y) g i
  have v := law 1 a.val (u.rep (y*π g)) i
  have w := law 1 a.val b.val (u.rep (y*π g*π i))
  rw [u.proj,one_mul] at p
  rw [show π a.val = 1 from a.property,mul_one,
    show a.val * _ = _ from u.decompose y g] at v
  rw [show π a.val = 1 from a.property,mul_one,hd a b,
    show b.val * _ = _ from u.decompose (y*π g) i] at w
  dsimp only
  rw [u.κ_mul,map_mul,← mul_assoc y]
  apply Additive.ofMul.injective
  replace p := congrArg Additive.ofMul p
  replace v := congrArg Additive.ofMul v
  replace w := congrArg Additive.ofMul w
  simp only [a,b,Subgroup.coe_mul,ofMul_mul,ofMul_div] at p v w ⊢
  linear_combination (norm := abel) p - v + w

end Section

namespace Data
variable (t : Data π q ω θ) (μ : K → G → G → A)
  (law : ∀ y g i j, μ (y*π g) i j * μ y g (i*j) = ω g i j * (μ y (g*i) j * μ y g i))

include law in
theorem extend_ratio (u : Section π) (d : π.ker → A)
    (hd : ∀ a b : π.ker, μ 1 a.val b.val / t.μ 1 a.val b.val = d a * d b / d (a*b)) :
    ∃ r : K → G → A, ∀ y g i, μ y g i / t.μ y g i = r y g * r (y*π g) i / r y (g*i) := by
  apply u.extend_primitive (fun y g i => μ y g i / t.μ y g i) _ d hd
  intro y g i j
  rw [div_mul_div_comm,law,t.moduleLaw,mul_div_mul_left_eq_div,div_mul_div_comm]

/-- Gauge change of the module constraint. The dual associator is unchanged. -/
def changeModule (r : K → G → A)
    (hr : ∀ y g i, μ y g i / t.μ y g i = r y g * r (y*π g) i / r y (g*i))
    (unit : ∀ b, μ (q b) 1 1 = μ 1 1 1) : Data π q ω θ where
  μ := μ
  γ b y g := t.γ b y g * r (q b * y) g / r y g
  f := t.f
  moduleLaw := law
  functorLaw b y g i := by
    have e := congrArg Additive.ofMul (t.functorLaw b y g i)
    have l := congrArg Additive.ofMul (hr (q b*y) g i)
    have m := congrArg Additive.ofMul (hr y g i)
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div,mul_assoc] at e l m ⊢
    linear_combination (norm := abel) e - l + m
  productLaw b c y g := by
    rw [map_mul,mul_assoc,← t.productLaw]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  associator := t.associator
  unit b := by
    have p := t.functorLaw b 1 1 1
    simp only [map_one,mul_one,t.unit,one_div,inv_one] at p
    replace p := div_eq_one.mp p.symm
    have w := hr (q b) 1 1
    have v := hr 1 1 1
    simp only [map_one,mul_one,unit,p,mul_div_cancel_right] at w v
    rw [t.unit,one_mul,mul_one,div_eq_one,← w,v]

end Data

end CatLib.Naidu

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:55:02 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.CosetData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # From a bitransitive associativity cochain to scalar module functors -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

/-- The right action on the common quotient. The first group acts from
the left, hence its inverse in the right action. -/
def move (π : G →* K) (q : B →* K) (y : K) (v : B × G) : K :=
  (q v.1)⁻¹ * y * π v.2

theorem move_mul (y : K) (v w : B × G) :
    move π q y (v*w) = move π q (move π q y v) w := by
  simp [move,mul_assoc]

/-- A two-cochain on the action groupoid with prescribed associativity
defect. Its mixed squares recover the module functors. -/
structure Biset (π : G →* K) (q : B →* K) (ω : G → G → G → A) (θ : B → B → B → A) where
  val : K → (B × G) → (B × G) → A
  law (y : K) (v w z : B × G) :
    val (move π q y v) w z * val y v (w*z) * ω v.2 w.2 z.2 =
      θ v.1 w.1 z.1 * (val y (v*w) z * val y v w)

  constant (y : K) : val y 1 1 = val 1 1 1

namespace Biset

variable (t : Biset π q ω θ) (h : IsNormalizedAssociator ω) (l : IsNormalizedAssociator θ)

def right (y : K) (g i : G) := (t.val y (1,g) (1,i))⁻¹

def mixed (b : B) (y : K) (g : G) :=
  t.val (q b * y) (b,1) (1,g) / t.val (q b * y) (1,g) (b,1)

def left (b c : B) (y : K) := (t.val (q (b*c) * y) (b,1) (c,1))⁻¹

include h l in
theorem mixed_right (b : B) (y : K) (g i : G) :
    t.mixed b y g * t.mixed b (y * π g) i / t.mixed b y (g*i) =
      t.right (q b * y) g i / t.right y g i := by
  have e := congrArg Additive.ofMul (t.law (q b * y) (b,1) (1,g) (1,i))
  have f := congrArg Additive.ofMul (t.law (q b * y) (1,g) (b,1) (1,i))
  have j := congrArg Additive.ofMul (t.law (q b * y) (1,g) (1,i) (b,1))
  apply Additive.ofMul.injective
  simp only [mixed,right,move,Prod.mk_mul_mk,map_one,inv_one,one_mul,mul_one,
    inv_mul_cancel_left,mul_assoc,h.left,h.middle,h.right,l.left,l.middle,
    ofMul_mul,ofMul_div,ofMul_inv] at e f j ⊢
  linear_combination (norm := abel) f - e - j

include h l in
theorem mixed_left (b c : B) (y : K) (g : G) :
    t.mixed b (q c * y) g * t.mixed c y g / t.mixed (b*c) y g =
      t.left b c (y * π g) / t.left b c y := by
  have e := congrArg Additive.ofMul (t.law (q b * (q c * y)) (b,1) (c,1) (1,g))
  have f := congrArg Additive.ofMul (t.law (q b * (q c * y)) (b,1) (1,g) (c,1))
  have j := congrArg Additive.ofMul (t.law (q b * (q c * y)) (1,g) (b,1) (c,1))
  apply Additive.ofMul.injective
  simp only [mixed,left,move,Prod.mk_mul_mk,map_one,map_mul,inv_one,one_mul,mul_one,
    inv_mul_cancel_left,mul_assoc,h.left,h.middle,l.left,l.middle,l.right,
    ofMul_mul,ofMul_div,ofMul_inv] at e f j ⊢
  linear_combination (norm := abel) e - f + j

/-- The pure right faces describe the module associator, the pure
left faces describe composition, and the mixed faces give (18) and (25). -/
def data (h : IsNormalizedAssociator ω) (l : IsNormalizedAssociator θ) : Data π q ω θ where
  μ := t.right
  γ := t.mixed
  f := t.left
  moduleLaw y g i j := by
    have e := congrArg Additive.ofMul (t.law y (1,g) (1,i) (1,j))
    apply Additive.ofMul.injective
    simp only [right,move,Prod.mk_mul_mk,map_one,inv_one,one_mul,l.left,
      ofMul_mul,ofMul_inv] at e ⊢
    linear_combination (norm := abel) -e
  functorLaw := t.mixed_right h l
  productLaw := t.mixed_left h l
  associator b c d y := by
    have e := congrArg Additive.ofMul (t.law (q b * (q c * (q d * y))) (b,1) (c,1) (d,1))
    apply Additive.ofMul.injective
    simp only [left,move,Prod.mk_mul_mk,map_one,map_mul,mul_one,inv_mul_cancel_left,mul_assoc,
      h.left,ofMul_mul,ofMul_inv,ofMul_div] at e ⊢
    linear_combination (norm := abel) -e
  unit b := by
    have e := t.mixed_right h l b 1 1 1
    simp only [map_one,mul_one,mul_div_cancel_right] at e
    change _ = (t.val _ 1 1)⁻¹ / (t.val 1 1 1)⁻¹ at e
    rw [t.constant,div_self'] at e
    exact e

end Biset

end CatLib.Naidu

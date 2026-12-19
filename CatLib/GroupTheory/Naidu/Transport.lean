/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:55:36 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Biset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Changing the representatives in a three-cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

/-- Prism comparing two strings of composable arrows, with vertices
related by the vertical arrows u₀, u₁, u₂. -/
def prism (ω : G → G → G → A) (u₀ u₁ u₂ a b x y : G) :=
  ω u₀ x y * ω a b u₂ / ω a u₁ y

theorem prism_law (h : IsAssociatorCocycle ω)
    (u₀ u₁ u₂ u₃ a b c x y z : G)
    (e : a * u₁ = u₀ * x) (f : b * u₂ = u₁ * y) (g : c * u₃ = u₂ * z) :
    prism ω u₁ u₂ u₃ b c y z * prism ω u₀ u₁ u₃ a (b*c) x (y*z) * ω a b c =
      ω x y z * (prism ω u₀ u₂ u₃ (a*b) c (x*y) z * prism ω u₀ u₁ u₂ a b x y) := by
  have p := congrArg Additive.ofMul (h u₀ x y z)
  have q := congrArg Additive.ofMul (h a u₁ y z)
  have r := congrArg Additive.ofMul (h a b u₂ z)
  have s := congrArg Additive.ofMul (h a b c u₃)
  rw [e] at q
  rw [f] at r
  rw [g] at s
  apply Additive.ofMul.injective
  simp only [prism,ofMul_mul,ofMul_div] at p q r s ⊢
  linear_combination (norm := abel) p - q + r - s

namespace Section

variable (u : Section π) (q : B →* K)

/-- The arrow on the chosen representatives. -/
def arrow (y : K) (v : B × G) :=
  u.rep y * v.2 * (u.rep (move π q y v))⁻¹

theorem arrow_proj (y : K) (v : B × G) : π (u.arrow q y v) = q v.1 := by
  rw [arrow,map_mul,map_mul,map_inv,u.proj,u.proj,move]
  simp [mul_assoc]

theorem arrow_mul (y : K) (v w : B × G) :
    u.arrow q y (v*w) = u.arrow q y v * u.arrow q (move π q y v) w := by
  simp [arrow,move_mul,mul_assoc]

theorem arrow_rep (y : K) (v : B × G) :
    u.arrow q y v * u.rep (move π q y v) = u.rep y * v.2 := inv_mul_cancel_right _ _

def correction (ω : G → G → G → A) (y : K) (v w : B × G) : A :=
  prism ω (u.rep y) (u.rep (move π q y v)) (u.rep (move π q (move π q y v) w))
    (u.arrow q y v) (u.arrow q (move π q y v) w) v.2 w.2

theorem correction_law (h : IsAssociatorCocycle ω) (y : K) (v w z : B × G) :
    u.correction q ω (move π q y v) w z * u.correction q ω y v (w*z) *
        ω (u.arrow q y v) (u.arrow q (move π q y v) w)
          (u.arrow q (move π q (move π q y v) w) z) =
      ω v.2 w.2 z.2 * (u.correction q ω y (v*w) z * u.correction q ω y v w) := by
  simp only [correction,move_mul,arrow_mul,Prod.snd_mul]
  exact prism_law h _ _ _ _ _ _ _ _ _ _ (u.arrow_rep q y v)
    (u.arrow_rep q _ w) (u.arrow_rep q _ z)

end Section

end CatLib.Naidu

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:07:29 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCoboundary
public import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # The cocycle of a pointed category times its tensor reverse -/

@[expose] public section
namespace CatLib
variable {G A : Type*} [Group G] [CommGroup A] (ω : G → G → G → A)

/-- The difference of the two pullbacks in Ostrik's Theorem 3.2. -/
def envelopingCocycle (x y z : G × G) : A := ω x.1 y.1 z.1 / ω x.2 y.2 z.2

/-- Reversing the tensor product and labeling the second factor by inverse degrees. -/
def reverseProductCocycle (x y z : G × G) : A :=
  ω x.1 y.1 z.1 / ω z.2⁻¹ y.2⁻¹ x.2⁻¹

/-- The last denominator absorbs the possibly nontrivial unit constraint. -/
def inversionCochain (a b : G) : A :=
  ω a b (b⁻¹*a⁻¹) / ω b b⁻¹ a⁻¹ / ω 1 1 a⁻¹

variable {ω} (h : IsAssociatorCocycle ω)
include h

theorem IsAssociatorCocycle.enveloping : IsAssociatorCocycle (envelopingCocycle ω) := by
  intro a b c d
  simp only [envelopingCocycle,Prod.fst_mul,Prod.snd_mul,div_mul_div_comm]
  rw [h a.1 b.1 c.1 d.1,h a.2 b.2 c.2 d.2]

theorem IsAssociatorCocycle.reverseProduct : IsAssociatorCocycle (reverseProductCocycle ω) := by
  intro a b c d
  simp only [reverseProductCocycle,Prod.fst_mul,Prod.snd_mul,mul_inv_rev,div_mul_div_comm]
  rw [h a.1 b.1 c.1 d.1]
  congr 1
  rw [mul_comm (ω d.2⁻¹ _ _),h d.2⁻¹ c.2⁻¹ b.2⁻¹ a.2⁻¹]
  ac_rfl

theorem IsAssociatorCocycle.inversion_gauge :
    IsAssociatorGauge (envelopingCocycle ω) (reverseProductCocycle ω)
      (fun x y => inversionCochain ω x.2 y.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
  have pent (x y z t : G) :
      Additive.ofMul (ω (x*y) z t) + Additive.ofMul (ω x y (z*t)) =
        Additive.ofMul (ω x y z) + Additive.ofMul (ω x (y*z) t) + Additive.ofMul (ω y z t) :=
    h x y z t
  have p := pent a b c (c⁻¹*(b⁻¹*a⁻¹))
  have q := pent b c (c⁻¹*b⁻¹) a⁻¹
  have r := pent c c⁻¹ b⁻¹ a⁻¹
  have s := pent 1 1 b⁻¹ a⁻¹
  simp only [mul_inv_cancel_left,mul_inv_cancel,one_mul,mul_assoc] at p q r s
  apply Additive.ofMul.injective
  simp only [envelopingCocycle,reverseProductCocycle,associatorCoboundary,inversionCochain,
    Prod.snd_mul,mul_inv_rev,mul_assoc,ofMul_div,ofMul_mul]
  linear_combination (norm := abel) p + q - r - s

end CatLib

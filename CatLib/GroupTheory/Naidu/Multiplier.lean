/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:59:26 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.ScalarProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Changing coordinates for the stabilizer multiplier

Compare the endomorphism of the fibre given by (2) with the left
action measured in a right-translated basis. No normalizer hypothesis
is needed to compare the values at two stabilizer elements.
-/

@[expose] public section
namespace CatLib.GelakiNaidu
open Subgroup
variable {G A : Type*} [Group G] [CommGroup A] {H : Subgroup G}
    (ω : G → G → G → A) (ψ : H → H → A)
local notation "N" => normalizer (H : Set G)

/-- Scalar of right translation back to the original fibre in (2). -/
def returnFactor (g : G) (a : H) : A := ψ a a⁻¹ / ω g a (a.val⁻¹)

/-- Multiplier in a right-translated basis. -/
def basedValue (g : G) (h t a b : H) : A :=
  ψ h t * conjugationCochain ω g h t / ψ a b

variable {ω ψ} (p : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (s : IsSubgroupAlgebraCochain (fun a b c => (ω a b c)⁻¹) H ψ)
    (u : ψ 1 1 = 1)

include p n s u in
theorem multiplier_change (g : G) (h t a b : H)
    (ha : g*a.val = h.val*g) (hb : g*b.val = t.val*g) :
    multiplierValue ω ψ g h t a b = basedValue ω ψ g h t a b *
      (returnFactor ω ψ g a * returnFactor ω ψ g b / returnFactor ω ψ g (a*b)) := by
  have ca : rightConjugation g h.val = a.val := by
    simp [rightConjugation,← ha,mul_assoc]
  have cb : rightConjugation g t.val = b.val := by
    simp [rightConjugation,← hb,mul_assoc]
  have ab : g*(a.val*b.val) = h.val*t.val*g := by rw [← mul_assoc,ha,mul_assoc,hb,mul_assoc]
  have un : ψ a 1 = 1 := by simpa [u,n.right] using s.right_unit a
  have p₁ := p h g b (b.val⁻¹)
  have p₂ := p g a b (b.val⁻¹)
  have p₃ := p g (a*b : H) (b.val⁻¹) (a.val⁻¹)
  have s₁ := s a b b⁻¹
  have s₂ := s (a*b) b⁻¹ a⁻¹
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel,mul_inv_cancel_right,
    n.right,un,ha,hb,ab] at p₁ p₂ p₃ s₁ s₂
  apply Additive.ofMul.injective
  replace p₁ := congrArg Additive.ofMul p₁
  replace p₂ := congrArg Additive.ofMul p₂
  replace p₃ := congrArg Additive.ofMul p₃
  replace s₁ := congrArg Additive.ofMul s₁
  replace s₂ := congrArg Additive.ofMul s₂
  simp only [multiplierValue,basedValue,conjugationCochain,ca,cb,returnFactor,
    Subgroup.coe_mul,mul_inv_rev,ofMul_one,ofMul_mul,ofMul_inv,ofMul_div] at p₁ p₂ p₃ s₁ s₂ ⊢
  linear_combination (norm := abel) p₂ - p₁ - p₃ + s₁ - s₂

end CatLib.GelakiNaidu

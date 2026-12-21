/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:57:02 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Scalars in Gelaki–Naidu, Section 5

Here ω is the scalar of the map from right to left parentheses in
the three module identities on p. 8. The forward associator is ω⁻¹.
The arguments a, b in the multiplier are the conjugates of h, t.
-/

@[expose] public section
namespace CatLib.GelakiNaidu
open Subgroup
variable {G A : Type*} [Group G] [CommGroup A] {H : Subgroup G}
    (ω : G → G → G → A) (ψ : H → H → A)
local notation "N" => normalizer (H : Set G)

/-- Equation (1) on a double-coset stabilizer. -/
def multiplierValue (g : G) (h t a b : H) : A :=
  ψ h t * ψ b⁻¹ a⁻¹ * (ω h t g * ω h (t.val*g) (b.val⁻¹)) /
    ω (h.val*t.val*g) (b.val⁻¹) (a.val⁻¹)

def conj (x : N) : H →* H where
  toFun h := ⟨x.val⁻¹*h.val*x.val,(mem_normalizer_iff''.mp x.property _).mp h.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' h t := Subtype.ext (by simp [mul_assoc])

theorem conj_val (x : N) (h : H) : (conj x h).val = x.val⁻¹*h.val*x.val := rfl

theorem slide (x : N) (h : H) : x.val * (conj x h).val = h.val * x.val := by
  simp [conj_val,← mul_assoc]

theorem conj_mul (x y : N) (h : H) : conj (x*y) h = conj y (conj x h) := by
  ext
  simp [conj_val,mul_assoc]

def multiplier (x : N) (h t : H) : A :=
  multiplierValue ω ψ x h t (conj x h) (conj x t)

/-- The displayed expression (5), with representative xy k. -/
def printedBeta (x y : N) (k h : H) : A :=
  let a := conj x h
  let b := conj y a
  let c := k⁻¹*b*k
  ψ (b*k) c⁻¹ / (ψ a⁻¹ a * ψ b⁻¹ (b*k)) *
    (ω a (a.val⁻¹) a * ω x a (a.val⁻¹) * ω a y k / ω y b k) *
    (ω b (b.val⁻¹) (b*k) * ω y b (b.val⁻¹) / ω y (b*k) (c.val⁻¹))

/-- Equation (7) for a product coefficient β and trivializations at x, y, xy k. -/
def factor (x : N) (β η₁ η₂ η₃ : H → A) (h : H) : A :=
  η₁ h * η₂ (conj x h) / η₃ h * β h

/-- Compatibility of the product coefficient with the multipliers, as in (6). -/
def Compatible (x y z : N) (β : H → A) : Prop :=
  ∀ h t, multiplier ω ψ z h t =
    (β h * β t / β (h*t)) * multiplier ω ψ x h t * multiplier ω ψ y (conj x h) (conj x t)

def Trivializes (x : N) (η : H → A) : Prop :=
  ∀ h t, η h * η t / η (h*t) = multiplier ω ψ x h t

theorem compatible_iff_character (x y z : N) (β η₁ η₂ η₃ : H → A)
    (e₁ : Trivializes ω ψ x η₁) (e₂ : Trivializes ω ψ y η₂) (e₃ : Trivializes ω ψ z η₃) :
    Compatible ω ψ x y z β ↔
      ∀ h t, factor x β η₁ η₂ η₃ (h*t) = factor x β η₁ η₂ η₃ h * factor x β η₁ η₂ η₃ t := by
  unfold Compatible
  apply forall_congr'
  intro h
  apply forall_congr'
  intro t
  rw [← e₃,← e₁,← e₂]
  simp only [factor,map_mul,div_eq_mul_inv]
  constructor <;> intro w <;> apply Additive.ofMul.injective <;>
    replace w := congrArg Additive.ofMul w <;>
    simp only [ofMul_mul,ofMul_inv] at w ⊢ <;>
    linear_combination (norm := abel) w

end CatLib.GelakiNaidu

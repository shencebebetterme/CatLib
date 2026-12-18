/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:39:13 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import CatLib.NumberTheory.TotalPositivity
public import CatLib.FusionRing.Dimension.GeneratorField
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.Witt.DimensionSignature

/-! # Signs of conjugate square roots -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- The square root of a totally positive dimension in the chosen embedding. -/
def root (x : ℂ) : ℂ := Real.sqrt x.re

/-- Positivity under every complex field automorphism. -/
def Positive (x : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ a : ℝ, 0 < a ∧ σ x = (a : ℂ)

variable {x y : ℂ} (σ : ℂ ≃+* ℂ)

theorem Positive.of_algebraic (h : IsTotallyPositiveAlgebraic x) : Positive x :=
  fun τ => h.choose_spec (τ.toRatAlgEquiv.toAlgHom.comp (algebraicClosure ℚ ℂ).val)

theorem Positive.real (h : Positive x) : ∃ a : ℝ, 0 < a ∧ x = (a : ℂ) :=
  h (RingEquiv.refl ℂ)

theorem Positive.mul (h : Positive x) (g : Positive y) : Positive (x*y) := by
  intro τ
  obtain ⟨a,ha,e⟩ := h τ
  obtain ⟨b,hb,f⟩ := g τ
  exact ⟨a*b, mul_pos ha hb, by rw [map_mul, e, f, Complex.ofReal_mul]⟩

theorem two : Positive 2 := fun τ => ⟨2, by norm_num, by rw [map_ofNat]; norm_num⟩

theorem Positive.conjugate (h : Positive x) : Positive (σ x) := fun τ => h (σ.trans τ)

theorem Positive.ne (h : Positive x) : x ≠ 0 := by
  obtain ⟨a,p,rfl⟩ := h.real
  exact Complex.ofReal_ne_zero.mpr p.ne'

theorem Positive.sq (h : Positive x) : root x ^ 2 = x := by
  obtain ⟨a,p,rfl⟩ := h.real
  rw [root, Complex.ofReal_re, ← Complex.ofReal_pow, Real.sq_sqrt p.le]

theorem Positive.nonzero (h : Positive x) : root x ≠ 0 := by
  intro e
  exact h.ne (by rw [← h.sq,e]; norm_num)

theorem Positive.product (h : Positive x) (g : Positive y) :
    root (x*y) = root x * root y := by
  obtain ⟨a,p,rfl⟩ := h.real
  obtain ⟨b,_,rfl⟩ := g.real
  simp only [root, ← Complex.ofReal_mul, Complex.ofReal_re, Real.sqrt_mul p.le]

/-- The signature at an automorphism, with values in the two units of ℤ. -/
def sign (x : ℂ) : ℤˣ := if σ (root x) = root (σ x) then 1 else -1

theorem Positive.action (h : Positive x) :
    σ (root x) = ((sign σ x : ℤ) : ℂ) * root (σ x) := by
  have e : σ (root x) ^ 2 = root (σ x) ^ 2 := by rw [← map_pow, h.sq, (h.conjugate σ).sq]
  unfold sign
  split
  next eq => simpa using eq
  next ne => simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left ne

theorem Positive.sign_mul (h : Positive x) (g : Positive y) :
    sign σ (x*y) = sign σ x * sign σ y := by
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  apply mul_right_cancel₀ (((h.mul g).conjugate σ).nonzero)
  rw [← (h.mul g).action, h.product g, map_mul, h.action, g.action, map_mul,
    (h.conjugate σ).product (g.conjugate σ), Units.val_mul, Int.cast_mul]
  ring

theorem Positive.sign_sq (h : Positive x) : sign σ (x^2) = 1 := by
  rw [pow_two, h.sign_mul σ h]
  rcases Int.units_eq_one_or (sign σ x) with e | e <;> simp [e]

theorem dimension {C : Type*} [Category* C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    Positive (categoricalDimOfIso ℂ s) :=
  Positive.of_algebraic (categoricalDimOfIso_totallyPositive ℂ s)

end CatLib.Signature

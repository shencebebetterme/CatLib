/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:25:50 +08:00
-/
module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.GroupTheory.OrderOfElement

/-! # Detection of torsion by rational logarithms -/

@[expose] public section
namespace CatLib

universe u

/-- Rational logarithms detect all elements of infinite order, without
any finite generation assumption on the ambient group. -/
theorem isOfFinOrder_of_log_eq_zero {G : Type u} [CommGroup G] (x : G)
    (h : ∀ χ : Additive G →+ ℚ, χ (Additive.ofMul x) = 0) : IsOfFinOrder x := by
  by_contra hx
  let f : ULift.{u} ℤ →ₗ[ℤ] Additive G :=
    (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul x)).comp ULift.moduleEquiv.toLinearMap
  have inj : Function.Injective f := by
    intro m n e
    change x ^ m.down = x ^ n.down at e
    rw [zpow_eq_zpow_iff_modEq,orderOf_eq_zero_iff.mpr hx] at e
    exact ULift.ext (by simpa [Int.ModEq] using e)
  let g : ULift.{u} ℤ →ₗ[ℤ] ULift.{u} ℚ :=
    (LinearMap.toSpanSingleton ℤ _ 1).comp ULift.moduleEquiv.toLinearMap
  let := (Module.Baer.of_divisible (ULift.{u} ℚ)).injective
  obtain ⟨p,hp⟩ := Module.Injective.out f inj g
  have w := hp (ULift.up 1)
  change p ((1 : ℤ) • Additive.ofMul x) = (1 : ℤ) • (1 : ULift.{u} ℚ) at w
  rw [one_smul,one_smul] at w
  have a := h ((ULift.moduleEquiv.toLinearMap.comp p).toAddMonoidHom)
  change (p (Additive.ofMul x)).down = 0 at a
  rw [w] at a
  exact one_ne_zero (α := ℚ) a

end CatLib

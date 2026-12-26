/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Zorn

@[expose] public section
/-! # Small quadratic forms with values in `ℂˣ` -/

namespace MetricGroupExamples

universe u v

/-- For a finite abelian group `A` and a field `k` there are at most `|A|` homomorphisms from `A`
to `kˣ` (independence of characters), so an injective map from `A` to them is bijective. -/
theorem bijective_of_injective {A : Type u} [AddCommGroup A] [Finite A] {k : Type v} [Field k]
    {φ : A → (A →ₗ[ℤ] Additive kˣ)} (hφ : Function.Injective φ) : Function.Bijective φ := by
  classical
  let ψ : (A →ₗ[ℤ] Additive kˣ) → (Multiplicative A →* k) := fun f =>
    { toFun := fun a => ((Additive.toMul (f (Multiplicative.toAdd a)) : kˣ) : k)
      map_one' := by rw [toAdd_one, map_zero, toMul_zero, Units.val_one]
      map_mul' := fun a b => by rw [toAdd_mul, map_add, toMul_add, Units.val_mul] }
  have hψ : Function.Injective ψ := fun f g h => LinearMap.ext fun a =>
    Additive.toMul.injective (Units.ext (DFunLike.congr_fun h (Multiplicative.ofAdd a)))
  have hli := (linearIndependent_monoidHom (Multiplicative A) k).comp ψ hψ
  have : Finite (A →ₗ[ℤ] Additive kˣ) := hli.finite
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (Multiplicative A)
  have := Fintype.ofFinite (A →ₗ[ℤ] Additive kˣ)
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  refine hφ.bijective_of_nat_card_le ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h.trans (le_of_eq (Fintype.card_congr (Equiv.refl A)))

end MetricGroupExamples

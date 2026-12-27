/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:06:38 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Cyclotomic powers with signed exponents -/

public section
namespace CatLib
open scoped IntermediateField

/-- Equality of integer powers at a known period, including negative powers. -/
theorem zpow_eq_of_period {k : Type*} [GroupWithZero k] {x : k} (nz : x ≠ 0)
    {N : ℕ} (hx : x ^ N = 1) {a b : ℤ} (h : a ≡ b [ZMOD (N : ℤ)]) : x ^ a = x ^ b := by
  let v := Units.mk0 x nz
  have vp : v ^ N = 1 := Units.ext (by simpa [v] using hx)
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0, v] using congrArg Units.val
    (zpow_eq_zpow_iff_modEq.mpr (h.of_dvd (by exact_mod_cast orderOf_dvd_of_pow_eq_one vp)) :
      v ^ a = v ^ b)

/-- A unit residue with an integer representative also has a natural
representative coprime to the modulus. -/
theorem coprime_residue_nat {M : ℕ} [NeZero M] {a : ℤ} (h : IsCoprime (M:ℤ) a) :
    ∃ k : ℕ, M.Coprime k ∧ (k : ℤ) ≡ a [ZMOD (M:ℤ)] := by
  let k := (a : ZMod M).val
  have lift : (k : ZMod M) = a := ZMod.natCast_zmod_val _
  have uk : IsUnit (a : ZMod M) := (ZMod.coe_int_isUnit_iff_isCoprime a M).mpr h
  exact ⟨k, ((ZMod.isUnit_iff_coprime k M).mp (lift ▸ uk)).symm,
    (ZMod.intCast_eq_intCast_iff _ _ M).mp (by simpa using lift)⟩

/-- Rational automorphisms agreeing on one element agree on its simple extension. -/
theorem algEquiv_eq_on_adjoin_simple {k K : Type*} [Field k] [Field K] [Algebra k K]
    {σ τ : K ≃ₐ[k] K} {ζ x : K} (eq : σ ζ = τ ζ) (hx : x ∈ k⟮ζ⟯) : σ x = τ x := by
  have h : σ.toAlgHom.comp k⟮ζ⟯.val = τ.toAlgHom.comp k⟮ζ⟯.val := by
    apply IntermediateField.adjoin_algHom_ext k
    rintro _ ⟨⟩
    exact eq
  exact DFunLike.congr_fun h ⟨_,hx⟩

/-- Signed powers coprime to the conductor act on all its roots simultaneously. -/
theorem CyclotomicProjection.zpower_automorphism {N : ℕ} [NeZero N] {a : ℤ}
    (cop : IsCoprime (N:ℤ) a) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : ℂ, x^N=1 → σ x=x^a := by
  obtain ⟨k,ck,r⟩ := coprime_residue_nat cop
  obtain ⟨σ,pow⟩ := power_automorphism (NeZero.pos N) ck
  refine ⟨σ,fun x hx => ?_⟩
  rw [pow x hx, ← zpow_natCast]
  exact zpow_eq_of_period (by rintro rfl; rw [zero_pow (NeZero.ne N)] at hx; exact zero_ne_one hx) hx r

end CatLib

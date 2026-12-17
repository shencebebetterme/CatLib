/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:28:00 +08:00
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.FieldTheory.Finite.Extension

/-! # Finite fields with a nontrivial involution

The cyclic Galois group over the prime field has a unique element of
order two. Consequently one need not specify either the order of the
fixed field or the formula for the involution in the unitary prime test.
-/

public section
namespace CatLib.Unitary
open FiniteField

theorem exists_frobenius {F : Type*} [Field F] [Finite F] [StarRing F]
    (nontrivial : ∃ x : F, star x ≠ x) :
    ∃ q : ℕ, 2 ≤ q ∧ Nat.card F = q^2 ∧ ∀ x : F, star x = x^q := by
  let := Fintype.ofFinite F
  obtain ⟨p,_,_,hp,_⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let := ZMod.algebra F p
  let σ : F →ₐ[ZMod p] F := {
    __ := starRingEnd F
    commutes' a := by
      change star (algebraMap (ZMod p) F a) = _
      rw [← ZMod.natCast_zmod_val a, map_natCast, star_natCast] }
  obtain ⟨i,hi⟩ := (bijective_frobeniusAlgHom_pow (ZMod p) F).2 σ
  change frobeniusAlgHom (ZMod p) F ^ i.val = σ at hi
  obtain ⟨i, low⟩ := i
  change frobeniusAlgHom (ZMod p) F ^ i = σ at hi
  have pos : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hi
    obtain ⟨x,hx⟩ := nontrivial
    exact hx (DFunLike.congr_fun hi.symm x)
  have div : Module.finrank (ZMod p) F ∣ i*2 := by
    rw [← orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, pow_mul, hi, pow_two]
    exact AlgHom.ext fun x => star_star x
  have eq : Module.finrank (ZMod p) F = i*2 := by
    obtain ⟨m, e⟩ := div
    have upper : m < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left (Module.finrank (ZMod p) F) h
      omega
    rw [show m = 1 from by
      by_contra ne
      rw [show m = 0 by omega, mul_zero] at e
      omega, mul_one] at e
    exact e.symm
  refine ⟨p ^ i, Nat.le_trans hp.two_le (Nat.le_self_pow pos.ne' _), ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p),
      ZMod.card, eq, pow_mul]
  · intro x
    have h := DFunLike.congr_fun hi x
    rw [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate, ZMod.card] at h
    exact h.symm

end CatLib.Unitary

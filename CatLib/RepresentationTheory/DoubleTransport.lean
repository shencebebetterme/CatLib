/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:38:29 +08:00
-/
module

public import CatLib.RepresentationTheory.DoubleCharacters
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! # The single-transporter formula for the finite group double -/

@[expose] public section
namespace CatLib.RepresentationTheory
open scoped Classical
open MulAut

variable {G k : Type*} [Group G] [Fintype G] [Field k] [CharZero k]
local notation "Z" g => Subgroup.centralizer ({g} : Set G)

omit [Fintype G] in
private theorem left (t x : G) : Equiv.mulLeft t x = t*x := rfl

omit [CharZero k] in
/-- Summing a function supported on the orbit of `g` over conjugators counts
each conjugate as many times as the order of the centralizer. -/
theorem sum_conjugates (g : G) (F : G → k) (outside : ∀ a, ¬IsConj g a → F a = 0) :
    ∑ x : G, F (conj x g) = (Nat.card (Z g) : k) * ∑ a : G, F a := by
  have count (a : G) :
      (∑ x : G, if conj x g = a then F a else 0) = (Nat.card (Z g) : k) * F a := by
    by_cases ha : IsConj g a
    · obtain ⟨t, rfl⟩ := isConj_iff.mp ha
      rw [← Equiv.sum_comp (Equiv.mulLeft t)]
      have mem (x : G) : conj (t*x) g = t*g*t⁻¹ ↔ x ∈ Z g := by
        rw [map_mul, MulAut.mul_apply, ← conj_apply t g, (conj t).injective.eq_iff,
          conj_apply, mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_singleton_iff]
      simp only [left, mem, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      let := Fintype.ofFinite (Z g)
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (fun x => x ∈ Z g)).symm
    · simp [outside a ha]
  rw [Finset.mul_sum]
  simp_rw [← count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The commuting-pair S sum for fluxes `g,h` reduces to BK (3.2.9).
`F` and `P` are oriented flux characters, supported on the two classes.
`f` and `p` express transport to the representative fiber, with the inverse
on the centralizer argument coming from the orientation. -/
theorem doubleCharacterEntry_of_flux (g h : G) (χ τ : G → k) (F P : G → G → k)
    (sf : ∀ a b, ¬IsConj g a → F a b = 0) (sp : ∀ a b, ¬IsConj h a → P a b = 0)
    (f : ∀ x b, F (conj x g) (conj x b) = if Commute g b then χ b⁻¹ else 0)
    (p : ∀ x b, P (conj x h) (conj x b) = if Commute h b then τ b⁻¹ else 0) :
    (∑ a : G, ∑ b : G, F a b * P b a) / Fintype.card G = doubleCharacterEntry g h χ τ := by
  let A (a b : G) := F a b * P b a
  have q (x : G) :
      ∑ y : G, A (conj x g) (conj y h) =
      ∑ z : G, if Commute g (z*h*z⁻¹) then χ (z*h⁻¹*z⁻¹) * τ (z⁻¹*g⁻¹*z) else 0 := by
    rw [← Equiv.sum_comp (Equiv.mulLeft x)]
    apply Finset.sum_congr rfl
    intro z _
    have cancel : conj z ((conj z)⁻¹ g) = g := by
      change (conj z * (conj z)⁻¹) g = g
      rw [mul_inv_cancel]
      rfl
    have ce : Commute h ((conj z)⁻¹ g) ↔ Commute g (conj z h) := by
      rw [commute_iff_eq, ← (conj z).injective.eq_iff, map_mul, map_mul]
      rw [cancel, commute_iff_eq, eq_comm]
    have e : P (conj (x*z) h) (conj x g) =
        (if Commute h ((conj z)⁻¹ g) then τ (((conj z)⁻¹ g)⁻¹) else 0) := by
      simpa only [map_mul, MulAut.mul_apply, cancel] using p (x*z) ((conj z)⁻¹ g)
    unfold A
    rw [left, e, map_mul, MulAut.mul_apply, f, ce]
    rw [← map_inv, ← map_inv]
    change (if Commute g (conj z h) then χ (conj z h⁻¹) else 0) *
      (if Commute g (conj z h) then τ ((conj z)⁻¹ g⁻¹) else 0) =
      if Commute g (conj z h) then χ (conj z h⁻¹) * τ ((conj z)⁻¹ g⁻¹) else 0
    split <;> simp
  have first := sum_conjugates g (fun a => ∑ b : G, A a b)
    (fun a ha => Finset.sum_eq_zero fun b _ => by simp [A, sf a b ha])
  have second (x : G) := sum_conjugates h (A (conj x g))
    (fun b hb => by simp [A, sp b _ hb])
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => (second x).symm.trans (q x)
  rw [← Finset.mul_sum, first, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  have a : (Nat.card (Z g) : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have b : (Nat.card (Z h) : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have c : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold doubleCharacterEntry
  rw [div_eq_div_iff c (mul_ne_zero a b), mul_comm _ (Fintype.card G : k), ← total]
  unfold A
  ring

end CatLib.RepresentationTheory

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:18:28 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Channels
public import CatLib.Models.TambaraYamagami.Symbols
import Mathlib.Tactic.Ring

/-! # Inverse Tambara–Yamagami associators

The inverse coefficient, written with left path first, replaces `χ` by `χ⁻¹`
and keeps `τ`. Apart from the four duality labels the nonempty matrices
are singletons. The remaining matrix is inverted by character orthogonality,
using `(Fintype.card A : k) * τ ^ 2 = 1`.
-/

@[expose] public section

universe z

namespace CatLib.TambaraYamagami

open Label

variable {A k : Type z} [AddCommGroup A] [DecidableEq A] [Field k]
    (χ : A → A → kˣ) (τ : k)

/-- A nonzero entry has two admissible fusion paths. -/
theorem fSymbol_support {a b c d p q : Label A} (h : fSymbol χ τ a b c d p q ≠ 0) :
    (fusion a b p ≠ 0 ∧ fusion p c d ≠ 0) ∧ (fusion b c q ≠ 0 ∧ fusion a q d ≠ 0) := by
  unfold fSymbol at h
  split at h
  · rename_i ok
    exact ⟨⟨ok.1, ok.2.1⟩, ok.2.2⟩
  · contradiction

/-- Reversing the external legs interchanges left and right paths for a symmetric pairing. -/
theorem fSymbol_reverse (sym : ∀ i j, χ i j = χ j i) (a b c d p q : Label A) :
    fSymbol χ τ a b c d p q = fSymbol χ τ c b a d q p := by
  unfold fSymbol
  rw [fusion_comm c b q, fusion_comm q a d, fusion_comm b a p, fusion_comm c p d]
  simp only [show (fusion b c q ≠ 0 ∧ fusion a q d ≠ 0 ∧ fusion a b p ≠ 0 ∧ fusion p c d ≠ 0) ↔
    (fusion a b p ≠ 0 ∧ fusion p c d ≠ 0 ∧ fusion b c q ≠ 0 ∧ fusion a q d ≠ 0) by tauto]
  split
  · cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;>
      first | rfl | simp only [sym]
  · rfl

private theorem unique_left_grp {a : A} {b p q : Label A}
    (hp : fusion (.grp a) b p ≠ 0) (hq : fusion (.grp a) b q ≠ 0) : p = q := by
  cases b <;> cases p <;> cases q <;> simp_all

private theorem unique_left {a b c d p q : Label A}
    (one : ¬(a = duality ∧ b = duality ∧ c = duality ∧ d = duality))
    (hp : fusion a b p ≠ 0 ∧ fusion p c d ≠ 0)
    (hq : fusion a b q ≠ 0 ∧ fusion q c d ≠ 0) : p = q := by
  cases a with
  | grp _ => exact unique_left_grp hp.1 hq.1
  | duality =>
    cases b with
    | grp _ =>
      rw [fusion_comm duality] at hp hq
      exact unique_left_grp hp.1 hq.1
    | duality =>
      cases c <;> cases d <;> cases p <;> cases q <;> simp_all
      grind

private theorem inverse_product {a b c d p : Label A}
    (one : ¬(a = duality ∧ b = duality ∧ c = duality ∧ d = duality))
    (hp : fusion a b p ≠ 0 ∧ fusion p c d ≠ 0) (q : Label A) :
    fSymbol χ τ a b c d p q * fSymbol χ⁻¹ τ a b c d p q =
      ((fusion a q d * fusion b c q : ℕ) : k) := by
  by_cases hq : fusion b c q ≠ 0 ∧ fusion a q d ≠ 0
  · rw [fusion_eq_one_of_ne_zero hq.1, fusion_eq_one_of_ne_zero hq.2, one_mul, Nat.cast_one]
    unfold fSymbol
    rw [ite_eq_left ⟨hp.1, hp.2, hq⟩, ite_eq_left ⟨hp.1, hp.2, hq⟩]
    have cancel (x y : A) : (χ x y : k) * (χ⁻¹ x y : k) = 1 := by
      change (χ x y : k) * ((χ x y)⁻¹ : kˣ) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;>
      first | exact one_mul 1 | exact cancel _ _ | exact (one ⟨rfl,rfl,rfl,rfl⟩).elim
  · simp only [not_and_or, not_not] at hq
    rcases hq with h | h <;> simp [fSymbol, h]

variable [Fintype A] [IsParameterPair χ τ]

/-- Orthogonality for the full Fourier block, including the normalization of the inverse. -/
theorem fourier_rows (x y : A) :
    ∑ z : A, (τ * ((χ x z)⁻¹ : kˣ)) * (τ * (χ y z : k)) = if x = y then (1 : k) else 0 := by
  have e (z : A) : (τ * ((χ x z)⁻¹ : kˣ)) * (τ * (χ y z : k)) =
      τ ^ 2 * (χ (y - x) z : k) := by
    rw [IsSymmetricBicharacter.map_sub_left (χ := χ), Units.val_mul]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, sum_bicharacter_eq_ite]
  by_cases h : x = y
  · subst y
    simp [mul_comm (τ ^ 2), IsParameterPair.card_mul_sq (χ := χ)]
  · simp [sub_eq_zero, h, Ne.symm h]

/-- Row inversion in the common index set `Label A`, extended by zero on forbidden paths. -/
theorem fSymbol_rows (a b c d p q : Label A) :
    ∑ z, fSymbol χ τ a b c d p z * fSymbol χ⁻¹ τ a b c d q z =
      if p = q ∧ fusion a b p ≠ 0 ∧ fusion p c d ≠ 0 then 1 else 0 := by
  by_cases one : a = duality ∧ b = duality ∧ c = duality ∧ d = duality
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := one
    cases p <;> cases q <;> simp [sum_label]
    simpa using fourier_rows χ τ _ _
  by_cases ok : p = q ∧ fusion a b p ≠ 0 ∧ fusion p c d ≠ 0
  · rw [ite_eq_left ok]
    obtain ⟨rfl,hp⟩ := ok
    simp_rw [inverse_product χ τ one hp]
    rw [← Nat.cast_sum, ← fusion_assoc, Finset.sum_eq_single p]
    · simp [fusion_eq_one_of_ne_zero hp.1, fusion_eq_one_of_ne_zero hp.2]
    · intro z _ hz
      by_contra h
      exact hz (unique_left one ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩ hp)
    · simp
  · rw [ite_eq_right ok]
    apply Finset.sum_eq_zero
    intro z _
    by_contra h
    have hp := (fSymbol_support χ τ (left_ne_zero_of_mul h)).1
    have hq := (fSymbol_support χ⁻¹ τ (right_ne_zero_of_mul h)).1
    exact ok ⟨unique_left one hp hq, hp⟩

/-- Column inversion follows by reversing the two external legs. -/
theorem fSymbol_columns (a b c d p q : Label A) :
    ∑ z, fSymbol χ⁻¹ τ a b c d z p * fSymbol χ τ a b c d z q =
      if p = q ∧ fusion b c p ≠ 0 ∧ fusion a p d ≠ 0 then 1 else 0 := by
  have sym := IsSymmetricBicharacter.symm (χ := χ)
  have sym' (i j : A) : χ⁻¹ i j = χ⁻¹ j i := congrArg Inv.inv (sym i j)
  simp_rw [fSymbol_reverse χ⁻¹ τ sym' a b c d, fSymbol_reverse χ τ sym a b c d,
    mul_comm (fSymbol χ⁻¹ τ c b a d p _)]
  rw [fSymbol_rows]
  by_cases he : p = q
  · subst q
    rw [fusion_comm c b p, fusion_comm p a d]
  · simp [he, Ne.symm he]

end CatLib.TambaraYamagami

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:18:47 +08:00
-/
module

public import Mathlib.FieldTheory.Finite.Trace

/-! # The Hermitian trace pairing on an odd-degree extension

If F has order Q² and [E : F] = d is odd, the Qᵈ-power map on E
restricts to the involution of F. The pairing obtained by tracing
x^(Q^d) y is nondegenerate and is preserved by norm-one multipliers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open Algebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  {Q d : ℕ}

/-- The square root of the field order is a Frobenius exponent. -/
private theorem exists_half_frobenius [Finite E] (cardE : Nat.card E = Q^(2*d)) :
    ∃ σ : E →+* E, ∀ x, σ x = x^(Q^d) := by
  let := Fintype.ofFinite E
  obtain ⟨ℓ, _, a, prime, size⟩ := FiniteField.card' E
  have : Fact ℓ.Prime := ⟨prime⟩
  have dvd : Q^d ∣ ℓ^(a : ℕ) := by
    rw [← size, ← Nat.card_eq_fintype_card, cardE, two_mul, pow_add]
    exact dvd_mul_right _ _
  obtain ⟨b, _, eq⟩ := (Nat.dvd_prime_pow prime).mp dvd
  exact ⟨iterateFrobenius E ℓ b, fun x => by rw [eq]; rfl⟩

/-- The trace pairing twisted in the first variable by the half-field Frobenius. -/
def singerPair (F : Type*) [Field F] [Algebra F E] (Q d : ℕ) (x y : E) : F :=
  trace F E (x^(Q^d) * y)

theorem singerPair_add (x y z : E) :
    singerPair F Q d x (y + z) = singerPair F Q d x y + singerPair F Q d x z := by
  simp only [singerPair, mul_add, map_add]

theorem singerPair_smul (x y : E) (a : F) :
    singerPair F Q d x (a • y) = a * singerPair F Q d x y := by
  simp only [singerPair, mul_smul_comm, map_smul, smul_eq_mul]

theorem singerPair_nondegenerate [Finite E] (x : E) (h : ∀ y, singerPair F Q d x y = 0) : x = 0 := by
  have z := (traceForm_nondegenerate F E).1 (x^(Q^d)) h
  exact eq_zero_of_pow_eq_zero z

theorem singerPair_isometry {t : E} (unit : t^(Q^d) * t = 1) (x y : E) :
    singerPair F Q d (t*x) (t*y) = singerPair F Q d x y := by
  rw [singerPair, singerPair, mul_pow, mul_mul_mul_comm, unit, one_mul]

variable [Finite F] [Finite E] [StarRing F]

/-- The odd-degree condition makes the trace pairing Hermitian over the base field. -/
theorem singerPair_hermitian (card : Nat.card F = Q^2)
    (star_pow : ∀ x : F, star x = x^Q) (odd : Odd d) (cardE : Nat.card E = Q^(2*d))
    (x y : E) : singerPair F Q d y x = star (singerPair F Q d x y) := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite E
  obtain ⟨σ, pow⟩ := exists_half_frobenius cardE
  have restrict (t : F) : t^(Q^d) = star t := by
    obtain ⟨m, hm⟩ := odd
    rw [hm, pow_succ, pow_mul t, pow_mul Q, ← card, Nat.card_eq_fintype_card,
      FiniteField.pow_card_pow, star_pow]
  have invol (t : E) : σ (σ t) = t := by
    rw [pow, pow, ← pow_mul, ← pow_add, ← two_mul, ← cardE, Nat.card_eq_fintype_card,
      FiniteField.pow_card]
  have tr (z : E) : trace F E (σ z) = star (trace F E z) := by
    apply FaithfulSMul.algebraMap_injective F E
    rw [← restrict, map_pow, ← pow, FiniteField.algebraMap_trace_eq_sum_pow,
      FiniteField.algebraMap_trace_eq_sum_pow, map_sum]
    simp only [map_pow]
  rw [singerPair, singerPair, ← tr, ← pow, ← pow, map_mul σ, invol, mul_comm]

end CatLib.Unitary

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:33:01 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Support

/-! # Congruences at the two-primary level

At conductor `4r`, distinct odd parameters `1 + 2j`, `0 ≤ j < r`, will
give orthogonal translates of a vector fixed by the lower subgroup of level
`8r`. The character that detects their differences is nontrivial on level
`2r`. This supplies a direct orthogonality proof of the local estimate in
Palcoux, *Grothendieck rings of rank 5*, §5.2, p. 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {a : ℕ}
local notation "N" => (2^a : ℕ)
local notation "R" => ZMod N

private theorem not_primitive_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  have one : χ = 1 := by
    apply MulChar.ext
    intro u
    rw [Subsingleton.elim u 1, Units.val_one, map_one, map_one]
  unfold DirichletCharacter.IsPrimitive
  rw [one, DirichletCharacter.conductor_one]
  decide

theorem binary_conductor (χ : DirichletCharacter ℂ N) (ne : χ ≠ 1) :
    ∃ b : ℕ, χ.conductor = 4 * 2^b := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp χ.conductor_dvd_level
  match k with
  | 0 => exact False.elim (ne (χ.eq_one_iff_conductor_eq_one.mpr hk))
  | 1 =>
    have h : ∃ ψ : DirichletCharacter ℂ χ.conductor, ψ.IsPrimitive :=
      ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩
    rw [hk, pow_one] at h
    obtain ⟨ψ, hp⟩ := h
    exact False.elim (not_primitive_two ψ hp)
  | b + 2 => exact ⟨b, by rw [hk, pow_add]; ring⟩

theorem even_nilpotent {d : ℕ} (hd : 2 ∣ d) : IsNilpotent (d:R) := by
  obtain ⟨e, rfl⟩ := hd
  refine ⟨a, ?_⟩
  rw [Nat.cast_mul, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem odd_unit (t : R) : IsUnit (1 + 2*t) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨a, ?_⟩
  have h : (2:R)^a = 0 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self N
  rw [mul_pow, h, zero_mul]

/-- Detect a character at its final nontrivial congruence subgroup. -/
theorem binary_move (χ : DirichletCharacter ℂ N) {r : ℕ} (hr : χ.conductor = 4*r) :
    ∃ (u : Rˣ) (x : R), χ.toUnitHom u ≠ 1 ∧ (u:R) = 1 + 2*r*x := by
  have pos : 0 < r := by
    have h := χ.conductor_ne_zero
    omega
  have lt : 2*r < N := by
    have h := Nat.le_of_dvd (by positivity : 0 < N) χ.conductor_dvd_level
    omega
  have ne : ¬ χ.conductor ∣ ((↑(2*r) : R)).val := by
    rw [ZMod.val_natCast_of_lt lt]
    intro h
    have l := Nat.le_of_dvd (by omega : 0 < 2*r) h
    omega
  simpa using exists_moving_parameter χ _ ne

/-- Every proper difference of indices has small enough two-adic valuation
that the final nontrivial congruence subgroup acts on its orbit. -/
theorem binary_difference {b : ℕ} {i j : Fin (2^b)} (lt : i < j) :
    (4 * ((j.val:R) - i.val)) ∣ 2 * (↑(2^b:ℕ):R) := by
  have hij : i.val < j.val := lt
  obtain ⟨s, m, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j.val - i.val ≠ 0)
  have hs : s < b := by
    have l : 2^s ≤ j.val - i.val := by
      apply Nat.le_of_dvd (by omega)
      exact ⟨m, eq⟩
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have div : 4 * 2^s ∣ 2 * 2^b := by
    have h := Nat.pow_dvd_pow 2 (by omega : s+2 ≤ b+1)
    simpa only [pow_add, pow_one, show (2:ℕ)^2=4 from rfl,
      mul_comm 4 (2^s), mul_comm 2 (2^b)] using h
  obtain ⟨t, ht⟩ := div
  let u := ZMod.unitOfCoprime m ((Nat.coprime_two_right.mpr odd).pow_right a)
  have hu : (u:R) = m := ZMod.coe_unitOfCoprime ..
  refine ⟨(↑u⁻¹:R) * t, ?_⟩
  rw [← Nat.cast_sub hij.le, eq, Nat.cast_mul, ← hu]
  have h := congrArg (fun n : ℕ => (n:R)) ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [h]
  calc
    _ = 4 * (↑(2^s : ℕ):R) * ((u:R)*(↑u⁻¹:R)) * t := by rw [u.mul_inv, mul_one]
    _ = _ := by ring

end CatLib.CongruenceProjection

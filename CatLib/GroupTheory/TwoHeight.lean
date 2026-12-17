/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:01:08 +08:00
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Two-height and detecting characters

In multiplicative notation the two-height of `a` is the supremum of the
integers `r` for which `a` has a `2^r`-th root. For an involution in a finite
abelian group, characters taking value `-1` detect the first power subgroup
that omits it. The least order of the square of such a character is exactly
two raised to this height.
-/

@[expose] public section
noncomputable section
namespace CatLib

section Monoid

variable {H K : Type*} [Monoid H] [Monoid K] {a : H} {r : ℕ}

/-- The two-height of a group element, written multiplicatively. -/
def twoHeight (a : H) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ b : H, b ^ (2 ^ n : ℕ) = a), (n : ℕ∞)

theorem le_twoHeight_iff :
    (r : ℕ∞) ≤ twoHeight a ↔ ∃ b : H, b ^ (2 ^ r : ℕ) = a := by
  constructor
  case mpr =>
    intro h
    unfold twoHeight
    exact le_iSup₂_of_le r h le_rfl
  cases r with
  | zero => exact fun _ => ⟨a, by simp⟩
  | succ r =>
    rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top _), twoHeight]
    simp only [lt_iSup_iff, ENat.natCast_lt_natCast]
    rintro ⟨n, ⟨b, hb⟩, hlt⟩
    obtain ⟨k, hk⟩ := pow_dvd_pow (2 : ℕ) (Nat.succ_le_of_lt hlt)
    exact ⟨b ^ k, by rw [← pow_mul, mul_comm, ← hk, hb]⟩

theorem twoHeight_le_iff :
    twoHeight a ≤ r ↔ ¬ ∃ b : H, b ^ (2 ^ (r + 1) : ℕ) = a := by
  rw [← le_twoHeight_iff, Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top _), not_lt]

theorem twoHeight_eq_zero_iff : twoHeight a = 0 ↔ ¬ ∃ b : H, b ^ 2 = a := by
  simpa using (twoHeight_le_iff (a := a) (r := 0))

@[simp] theorem twoHeight_one : twoHeight (1 : H) = ⊤ := by
  exact ENat.eq_top_iff_forall_ge.mpr fun _ => le_twoHeight_iff.mpr ⟨1, one_pow _⟩

theorem twoHeight_le_map (f : H →* K) (a : H) : twoHeight a ≤ twoHeight (f a) := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  obtain ⟨b, hb⟩ := le_twoHeight_iff.mp hn
  exact le_twoHeight_iff.mpr ⟨f b, by rw [← map_pow, hb]⟩

@[simp] theorem twoHeight_map (e : H ≃* K) (a : H) : twoHeight (e a) = twoHeight a := by
  apply le_antisymm _ (twoHeight_le_map e.toMonoidHom a)
  simpa using twoHeight_le_map e.symm.toMonoidHom (e a)

theorem twoHeight_prod (a : H) (b : K) :
    twoHeight (a, b) = min (twoHeight a) (twoHeight b) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro r
  rw [le_min_iff, le_twoHeight_iff, le_twoHeight_iff, le_twoHeight_iff]
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    exact ⟨⟨x, congrArg Prod.fst h⟩, ⟨y, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact ⟨(x, y), rfl⟩

end Monoid

/-- The middle residue in a cyclic group of order `2^(r+1)` has height `r`. -/
theorem twoHeight_zmod (r : ℕ) :
    twoHeight (Multiplicative.ofAdd ((2 : ZMod (2 ^ (r + 1))) ^ r)) = r := by
  apply le_antisymm
  · rw [twoHeight_le_iff]
    rintro ⟨b, hb⟩
    change (2 ^ (r + 1) : ℕ) • b.toAdd = (2 : ZMod (2 ^ (r + 1))) ^ r at hb
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hb
    have h : ((2 ^ r : ℕ) : ZMod (2 ^ (r + 1))) = 0 := by simpa using hb.symm
    rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at h
    exact Nat.not_succ_le_self _ h
  · apply le_twoHeight_iff.mpr
    refine ⟨Multiplicative.ofAdd 1, ?_⟩
    change (2 ^ r : ℕ) • (1 : ZMod (2 ^ (r + 1))) = 2 ^ r
    simp

theorem twoHeight_eq_top_iff {H : Type*} [Group H] [Finite H] {a : H} (ha : a ^ 2 = 1) :
    twoHeight a = ⊤ ↔ a = 1 := by
  refine ⟨fun ht => ?_, fun h => by rw [h, twoHeight_one]⟩
  by_contra hn
  obtain ⟨b, hb⟩ := le_twoHeight_iff.mp (ENat.eq_top_iff_forall_ge.mp ht (Nat.card H))
  have ho : orderOf b = 2 ^ (Nat.card H + 1) :=
    orderOf_eq_prime_pow (by rwa [hb]) (by rw [pow_succ, pow_mul, hb, ha])
  have bound := Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard b)
  rw [ho] at bound
  exact Nat.lt_two_pow_self.not_ge (bound.trans (Nat.le_succ _))

section Characters

variable {H : Type*} [CommGroup H] {a : H} {r m : ℕ}

/-- A sign can be detected by a character of exponent dividing `m` precisely
when the sign is nontrivial in the quotient by `m`-th powers. -/
theorem exists_detectingCharacter_iff [Finite H] (ha : a ^ 2 = 1) :
    (∃ χ : H →* ℂˣ, χ a = -1 ∧ ∀ x, χ x ^ m = 1) ↔ ¬ ∃ b : H, b ^ m = a := by
  constructor
  · rintro ⟨χ, hχ, hpow⟩ ⟨b, rfl⟩
    rw [map_pow, hpow] at hχ
    exact (by norm_num : (1 : ℂ) ≠ -1) (congrArg Units.val hχ)
  · intro hn
    change a ∉ (powMonoidHom m).range at hn
    rw [← CommGroup.forall_monoidHom_apply_eq_one_iff ℂ] at hn
    push Not at hn
    obtain ⟨χ, hpow, hχ⟩ := hn
    refine ⟨χ, ?_, fun x => by rw [← map_pow]; exact hpow _ ⟨x, rfl⟩⟩
    have hsq : (χ a : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow, ha, map_one, Units.val_one]
    exact Units.ext ((sq_eq_one_iff.mp hsq).resolve_left fun h => hχ (Units.ext h))

/-- A `2^r`-th root of the sign maps to an element of order exactly `2^(r+1)`. -/
theorem twoHeight_dvd_of_detectingCharacter (h : (r : ℕ∞) ≤ twoHeight a)
    {χ : H →* ℂˣ} (hχ : χ a = -1) (hpow : ∀ x, χ x ^ (2 * m) = 1) : 2 ^ r ∣ m := by
  obtain ⟨b, hb⟩ := le_twoHeight_iff.mp h
  have hroot : χ b ^ (2 ^ r : ℕ) = -1 := by rw [← map_pow, hb, hχ]
  have ho : orderOf (χ b) = 2 ^ (r + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hroot]
      intro he
      exact (by norm_num : (-1 : ℂ) ≠ 1) (congrArg Units.val he)
    · rw [pow_succ, pow_mul, hroot]
      simp
  have hd := orderOf_dvd_of_pow_eq_one (hpow b)
  rw [ho, pow_succ'] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd

/-- The first power of two annihilating a squared detecting character. -/
theorem twoHeight_le_iff_exists_character [Finite H] (ha : a ^ 2 = 1) :
    twoHeight a ≤ r ↔ ∃ χ : H →* ℂˣ, χ a = -1 ∧ ∀ x, χ x ^ (2 * 2 ^ r) = 1 := by
  rw [twoHeight_le_iff, exists_detectingCharacter_iff ha, pow_succ']

/-- At finite height the least positive exponent annihilating the square
of some detecting character is `2^r`. -/
theorem twoHeight_isLeast [Finite H] (ha : a ^ 2 = 1) (hr : twoHeight a = r) :
    IsLeast {m : ℕ | 0 < m ∧ ∃ χ : H →* ℂˣ, χ a = -1 ∧ ∀ x, χ x ^ (2 * m) = 1}
      (2 ^ r) := by
  refine ⟨⟨by positivity, (twoHeight_le_iff_exists_character ha).mp hr.le⟩, ?_⟩
  rintro m ⟨hm, χ, hχ, hpow⟩
  exact Nat.le_of_dvd hm (twoHeight_dvd_of_detectingCharacter hr.ge hχ hpow)

end Characters
end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:03:20 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.MaxPowDiv

/-! # Orders of roots permuted by squares of Galois automorphisms

For a list of `s` roots, every such permutation has order dividing `s!`.
On the odd part of the conductor use the automorphism raising roots to
the second power, and on the 2-primary part use the third power.
-/

@[expose] public section
namespace CatLib
open scoped Classical

/-- A common multiple of all such periods for lists of length `s`. -/
def galoisPeriodBound (s : ℕ) : ℕ :=
  (3 ^ (2 * s.factorial) - 1) * (2 ^ (2 * s.factorial) - 1)

theorem galoisPeriodBound_pos (s : ℕ) : 0 < galoisPeriodBound s :=
  Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by positivity)))
    (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by positivity)))

variable {I : Type*} [Fintype I] (t : I → ℂ)
    (symm : ∀ σ : ℂ ≃+* ℂ, ∃ π : Equiv.Perm I, ∀ i, σ (σ (t i)) = t (π i))
    {N : ℕ} (pos : 0 < N) (period : ∀ n, N ∣ n ↔ ∀ i, t i ^ n = 1)

include symm pos period in
/-- Every factor `b` of the exact period divides `k^(2·s!) − 1` for `k` coprime to `b`. -/
theorem factor_dvd_galois_power {a b k : ℕ} (eq : N = a*b) (hk : 0 < k)
    (co : b.Coprime k) : b ∣ k ^ (2 * (Fintype.card I).factorial) - 1 := by
  rw [eq] at pos
  have ha : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at pos
  have hb : 0 < b := Nat.pos_of_ne_zero fun e => by simp [e] at pos
  obtain ⟨σ,powσ⟩ := CyclotomicProjection.power_automorphism hb co
  obtain ⟨π,hπ⟩ := symm σ.toRingEquiv
  let u := fun i => t i ^ a
  have root (i : I) : u i ^ b = 1 := by
    rw [show u i = t i ^ a from rfl, ← pow_mul, ← eq]
    exact (period N).mp dvd_rfl i
  have step (i : I) : u (π i) = u i ^ (k^2) := by
    change t (π i) ^ a = _
    rw [← hπ, ← map_pow, ← map_pow]
    change σ (σ (u i)) = _
    rw [powσ _ (root i),map_pow,powσ _ (root i),← pow_mul,pow_two]
  have iter (i : I) (n : ℕ) : u ((π^n) i) = u i ^ (k ^ (2*n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply,step,ih,← pow_mul,← pow_add,Nat.mul_succ]
  apply (Nat.mul_dvd_mul_iff_left ha).mp
  rw [← eq,period]
  intro i
  rw [pow_mul]
  have h := iter i (Fintype.card I).factorial
  have hx : π ^ (Fintype.card I).factorial = 1 := by
    rw [← Fintype.card_perm]
    exact pow_card_eq_one
  rw [hx,Equiv.Perm.one_apply] at h
  have nz : u i ≠ 0 := by
    intro z
    have e := root i
    rw [z,zero_pow hb.ne'] at e
    exact zero_ne_one e
  apply mul_right_cancel₀ nz
  change u i ^ (_ - 1) * u i = 1 * u i
  rw [pow_sub_one_mul (by positivity),one_mul]
  exact h.symm

include symm pos period in
/-- A rank-only divisibility bound on the exact simultaneous order. -/
theorem period_dvd_galoisPeriodBound : N ∣ galoisPeriodBound (Fintype.card I) := by
  obtain ⟨a,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 2 (by decide)
  rw [eq]
  exact Nat.mul_dvd_mul
    (factor_dvd_galois_power t symm pos period (eq.trans (mul_comm _ _))
      (by decide : 0 < 3) ((by decide : Nat.Coprime 2 3).pow_left a))
    (factor_dvd_galois_power t symm pos period eq (by decide : 0 < 2)
      (Nat.prime_two.coprime_iff_not_dvd.mpr hb).symm)

end CatLib

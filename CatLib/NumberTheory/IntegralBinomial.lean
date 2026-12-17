/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:32:57 +08:00
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.NumberTheory.NumberField.House
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Linarith

/-!
# Algebraic integers with integral binomial coefficients

If every `choose x n` is an algebraic integer in characteristic zero, then
`x` is an ordinary integer. Translate by a natural number `m` larger than
the house of `x`. Every conjugate of `n * choose (x+m) n` is then bounded
independently of `n ≥ m`. The unscaled coefficients must eventually vanish.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, Exercise 9.9.10.
-/

@[expose] public section
noncomputable section
namespace CatLib
open NumberField

variable {K : Type*} [Field K] [CharZero K]

/-- The recurrence `(n+1) choose(x,n+1) = (x-n) choose(x,n)`. -/
theorem choose_step (x : K) (n : ℕ) :
    ((n : K) + 1) * Ring.choose x (n+1) = (x-n) * Ring.choose x n := by
  simpa [Nat.choose_succ_self_right, nsmul_eq_mul, mul_comm] using
    (Ring.choose_smul_choose x (Nat.le_succ n))

/-- A zero binomial coefficient forces `x` to be a natural number less than `n`. -/
theorem natCast_of_choose_eq_zero (x : K) (n : ℕ) (h : Ring.choose x n = 0) :
    ∃ m : ℕ, m < n ∧ x = m := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    have e := (choose_step x n).symm
    rw [h, mul_zero] at e
    rcases mul_eq_zero.mp e with e | e
    · exact ⟨n, Nat.lt_succ_self _, sub_eq_zero.mp e⟩
    obtain ⟨m, hm, rfl⟩ := ih e
    exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩

/-- Translating by a natural number preserves binomial integrality. -/
theorem integral_choose_add_nat (x : K) (h : ∀ n, IsIntegral ℤ (Ring.choose x n)) (m n : ℕ) :
    IsIntegral ℤ (Ring.choose (x + m) n) := by
  induction m generalizing n with
  | zero => simpa using h n
  | succ m ih =>
    cases n with
    | zero => rw [Ring.choose_zero_right]; exact isIntegral_one
    | succ n =>
      rw [Nat.cast_succ, ← add_assoc, Ring.choose_succ_succ]
      exact (ih n).add (ih _)

section NumberField
variable {L : Type*} [Field L] [NumberField L]

/-- All conjugates satisfy the same bound, valid as soon as `house x ≤ m ≤ n`. -/
theorem norm_choose_shift_bound (x : L) (m : ℕ) (hm : house x ≤ m)
    (σ : L →+* ℂ) (n : ℕ) (hn : m ≤ n) :
    n * ‖σ (Ring.choose (x + m) n)‖ ≤ m * house (Ring.choose (x + m) m) := by
  induction n, hn using Nat.le_induction with
  | base => exact mul_le_mul_of_nonneg_left (norm_embedding_le_house _ _) (by positivity)
  | succ n h ih =>
    have hdiff : ‖σ (x + m - n)‖ ≤ n := by
      simp only [map_sub, map_add, map_natCast, add_sub_assoc]
      refine (norm_add_le _ _).trans ?_
      have hv : ‖(m : ℂ) - n‖ = (n : ℝ) - m := by
        rw [norm_sub_rev, ← Nat.cast_sub h, Complex.norm_natCast, Nat.cast_sub h]
      rw [hv]
      linarith [(norm_embedding_le_house x σ).trans hm]
    have e := congrArg (fun t => ‖σ t‖) (choose_step (x + m) n)
    simp only [map_mul, norm_mul, ← Nat.cast_succ, map_natCast, Complex.norm_natCast] at e
    exact e.le.trans ((mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans ih)

/-- In a number field, integrality of all `choose x n` characterizes integer elements. -/
theorem intCast_of_integral_choose_numberField (x : L)
    (h : ∀ n, IsIntegral ℤ (Ring.choose x n)) : ∃ a : ℤ, x = a := by
  obtain ⟨m, hm⟩ := exists_nat_gt (house x)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (m : ℝ) (m * house (Ring.choose (x + m) m)))
  obtain ⟨mn, b⟩ := max_lt_iff.mp hn
  have mn' : m ≤ n := by exact_mod_cast mn.le
  let a : 𝓞 L := ⟨Ring.choose (x + m) n, integral_choose_add_nat x h m n⟩
  have z : a = 0 := by
    by_contra ha
    obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm ha
    exact (not_le.mpr b) ((le_mul_of_one_le_right (by positivity : 0 ≤ (n : ℝ)) hσ).trans
      (norm_choose_shift_bound x m hm.le σ n mn'))
  obtain ⟨i, _, hi⟩ := natCast_of_choose_eq_zero (x + m) n (congrArg Subtype.val z)
  exact ⟨(i : ℤ) - m, by simpa using eq_sub_of_add_eq hi⟩

end NumberField

/-- Binomial integrality in any characteristic-zero field forces `x ∈ ℤ`. -/
theorem intCast_of_integral_choose (x : K)
    (h : ∀ n, IsIntegral ℤ (Ring.choose x n)) : ∃ a : ℤ, x = a := by
  have hx : IsIntegral ℤ x := by simpa using h 1
  let L := IntermediateField.adjoin ℚ ({x} : Set K)
  let : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional (hx.tower_top (A := ℚ))
  let : NumberField L := {}
  let y : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hy (n : ℕ) : IsIntegral ℤ (Ring.choose y n) := by
    apply (isIntegral_algHom_iff L.val.toRingHom.toIntAlgHom L.val.injective).mp
    change IsIntegral ℤ (L.val (Ring.choose y n))
    rw [Ring.map_choose]
    exact h n
  obtain ⟨a, ha⟩ := intCast_of_integral_choose_numberField y hy
  exact ⟨a, (congrArg L.val ha).trans (map_intCast L.val a)⟩

end CatLib

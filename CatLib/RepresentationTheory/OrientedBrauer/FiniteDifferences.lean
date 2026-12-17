/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:01:23 +08:00
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial sequences and the odd row recurrence

The dimension estimates below require only vanishing of sufficiently
high forward differences. This criterion works over any coefficient
field of characteristic zero, even one without a chosen order.
-/

@[expose] public section
namespace CatLib.OrientedBrauer
open Function

variable {k : Type*} [Field k] {f g : ℕ → k}

/-- A sequence annihilated by a finite iterate of the forward difference. -/
def PolynomialSequence (f : ℕ → k) : Prop := ∃ m : ℕ, (fwdDiff 1)^[m] f = 0

namespace PolynomialSequence

theorem higher {m n : ℕ} (h : (fwdDiff 1)^[m] f = 0) (le : m ≤ n) :
    (fwdDiff 1)^[n] f = 0 := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [iterate_succ_apply', ih]
    exact fwdDiff_const 1 (0:k)

theorem zero : PolynomialSequence (0 : ℕ → k) := ⟨0,rfl⟩

theorem add (hf : PolynomialSequence f) (hg : PolynomialSequence g) :
    PolynomialSequence (f + g) := by
  obtain ⟨m,h⟩ := hf
  obtain ⟨n,e⟩ := hg
  refine ⟨max m n, ?_⟩
  rw [fwdDiff_iter_add, higher h (le_max_left _ _), higher e (le_max_right _ _), add_zero]

theorem sub (hf : PolynomialSequence f) (hg : PolynomialSequence g) :
    PolynomialSequence (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul k g]
  obtain ⟨n,e⟩ := hg
  exact hf.add ⟨n, by rw [fwdDiff_iter_const_smul,e,smul_zero]⟩

theorem sum {ι : Type*} [Fintype ι] (u : ι → ℕ → k) (hu : ∀ i, PolynomialSequence (u i)) :
    PolynomialSequence (fun n => ∑ i, u i n) := by
  classical
  suffices ∀ s : Finset ι, PolynomialSequence (∑ i ∈ s, u i) by
    rw [show (fun n => ∑ i, u i n) = ∑ i, u i from by funext n; rw [Finset.sum_apply]]
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s e ih => rw [Finset.sum_insert e]; exact (hu i).add ih

theorem of_difference (h : PolynomialSequence (fwdDiff 1 f)) : PolynomialSequence f := by
  obtain ⟨n,e⟩ := h
  exact ⟨n+1, by rw [iterate_succ_apply, e]⟩

/-- Recurrence for a row with one extra point. -/
def oddStep (r : ℕ) (f : ℕ → k) (n : ℕ) : k :=
  (2 * (n:k) + (2 * (r:k) + 1)) * f n - 2 * (n:k) * f (n-1)

theorem difference_oddStep (r : ℕ) (f : ℕ → k) :
    fwdDiff 1 (oddStep r f) = oddStep (r+1) (fwdDiff 1 f) := by
  funext n
  cases n <;> simp only [fwdDiff, oddStep, Nat.cast_zero,
    Nat.succ_sub_one, Nat.zero_sub, Nat.cast_succ] <;> ring

variable [CharZero k]

private theorem oddStep_injective (r : ℕ) (h : oddStep r f = 0) : f = 0 := by
  funext n
  induction n with
  | zero =>
    have e := congrFun h 0
    have z : (2 * (r:k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*r)
    simpa [oddStep, z] using e
  | succ n ih =>
    have e := congrFun h (n+1)
    have z : (2 * ((n+1:ℕ):k) + (2 * (r:k) + 1)) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (2 * (n+1) + 2*r)
    change f n = 0 at ih
    rw [oddStep, Nat.succ_sub_one, ih, mul_zero, sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left z

theorem of_oddStep (h : PolynomialSequence (oddStep 0 f)) : PolynomialSequence f := by
  obtain ⟨m,e⟩ := h
  refine ⟨m, oddStep_injective m ?_⟩
  suffices ∀ i, oddStep i ((fwdDiff 1)^[i] f) = (fwdDiff 1)^[i] (oddStep 0 f) by
    rw [this, e]
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ← difference_oddStep, ih]

/-- Vanishing differences descend along the embedding of the rationals. -/
theorem of_cast (a : ℕ → ℚ) (hf : PolynomialSequence f) (e : ∀ n, f n = (a n : k)) :
    PolynomialSequence a := by
  obtain ⟨m,h⟩ := hf
  have commute (i : ℕ) (n : ℕ) :
      (fwdDiff 1)^[i] f n = (((fwdDiff 1)^[i] a n : ℚ) : k) := by
    induction i generalizing n with
    | zero => exact e _
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', fwdDiff, fwdDiff, ih, ih, Rat.cast_sub]
  refine ⟨m, ?_⟩
  funext n
  apply Rat.cast_injective (α := k)
  rw [← commute, h, Pi.zero_apply, Pi.zero_apply, Rat.cast_zero]

/-- A bounded rational polynomial sequence is constant. -/
theorem eq_initial {a : ℕ → ℚ} (p : PolynomialSequence a) (B : ℚ)
    (h : ∀ n, -B ≤ a n ∧ a n ≤ B) (n : ℕ) : a n = a 0 := by
  obtain ⟨m,e⟩ := p
  induction m generalizing a B n with
  | zero => change a = 0 at e; rw [e]; rfl
  | succ m ih =>
    rw [iterate_succ_apply] at e
    let c := a 1 - a 0
    have step (j : ℕ) : a (j+1) - a j = c := by
      apply ih (a := fwdDiff 1 a) (B := 2 * B) _ j e
      intro i
      unfold fwdDiff
      constructor <;> linarith [h i, h (i+1)]
    have affine (j : ℕ) : a j = a 0 + j * c := by
      induction j with
      | zero => simp
      | succ j prev => rw [Nat.cast_succ]; linarith [step j]
    have z : c = 0 := by
      rcases lt_trichotomy c 0 with neg | eq | pos
      · obtain ⟨j,hj⟩ := exists_nat_gt ((B + a 0) / (-c))
        have lt := (div_lt_iff₀ (neg_pos.mpr neg)).mp hj
        linarith [h j, affine j]
      · exact eq
      · obtain ⟨j,hj⟩ := exists_nat_gt ((B - a 0) / c)
        have lt := (div_lt_iff₀ pos).mp hj
        linarith [h j, affine j]
    rw [affine n,z,mul_zero,add_zero]

end PolynomialSequence
end CatLib.OrientedBrauer

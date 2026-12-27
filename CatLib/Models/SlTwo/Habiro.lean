/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:03:16 +08:00
-/
module

public import CatLib.Models.SlTwo.FundamentalPhase
public import CatLib.NumberTheory.Habiro.Injectivity

/-! # Symmetric quantum factorials in cyclotomic series
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

open Finset Polynomial

theorem qPhase_pow (k n m : ℕ) : qPhase k n ^ m = qPhase k (n*m) := by
  induction m with
  | zero => simp [qPhase]
  | succ m ih => rw [pow_succ, ih, Nat.mul_succ, qPhase_add]

/-- The square of the symmetric parameter is primitive of order `k+2`. -/
theorem isPrimitiveRoot_qPhase_two (k : ℕ) : IsPrimitiveRoot (qPhase k 2) (k+2) := by
  convert Complex.isPrimitiveRoot_exp (k+2) (by omega) using 1
  unfold qPhase
  congr 1
  push_cast
  ring

/-- Geometric sum form of a symmetric quantum integer. -/
theorem qPhase_mul_qNumber_succ (k n : ℕ) :
    qPhase k n * (qNumber k (n+1) : ℂ) = ∑ i ∈ range (n+1), qPhase k 2 ^ i := by
  induction n with
  | zero => simp [qPhase]
  | succ n ih =>
    rw [sum_range_succ, ← ih, qPhase_pow, show 2 * (n+1) = n+(n+1+1) by omega,
      qPhase_add k n (n+1+1), qPhase_add k n 1, mul_assoc, mul_comm (qPhase k 1),
      qNumber_mul_phase]
    simp only [qNumber_one, Complex.ofReal_one, mul_one]
    ring

/-- Conversion from the Habiro variable to the symmetric Racah convention. -/
theorem qPochhammer_eq_qFactorial (k n : ℕ) :
    qPochhammer (qPhase k 2) n =
      (1 - qPhase k 2) ^ n * qPhase k (∑ i ∈ range n, i) * (qFactorial k n : ℂ) := by
  induction n with
  | zero => simp [qPhase]
  | succ n ih =>
    have h : 1 - qPhase k 2 ^ (n+1) =
        (1 - qPhase k 2) * (qPhase k n * (qNumber k (n+1) : ℂ)) := by
      rw [qPhase_mul_qNumber_succ, mul_neg_geom_sum]
    rw [qPochhammer_succ, h, ih, qFactorial, qFactorial, prod_range_succ,
      sum_range_succ, qPhase_add, pow_succ, Complex.ofReal_mul]
    ring

/-- Evaluation of any polynomial cyclotomic series in the `sl₂` level-`k` convention. -/
theorem eval_ofSeries_qFactorial (k : ℕ) (a : ℕ → ℤ[X]) :
    HabiroRing.eval (qPhase k 2) ((isPrimitiveRoot_qPhase_two k).isOfFinOrder (by omega))
      (HabiroRing.ofSeries a) =
      ∑ i ∈ range (k+2), aeval (qPhase k 2) (a i) *
        ((1 - qPhase k 2) ^ i * qPhase k (∑ j ∈ range i, j) * (qFactorial k i : ℂ)) := by
  rw [HabiroRing.eval_ofSeries _ _ (isPrimitiveRoot_qPhase_two k).eq_orderOf.ge]
  simp only [qPochhammer_eq_qFactorial]

/-- The values at sufficiently high levels already determine an integral Habiro
element. Only the levels with `k+2` a power of two are needed. -/
theorem eq_of_eval_qPhase_eq {x y : HabiroRing ℤ} (b : ℕ)
    (h : ∀ k ≥ b, (∃ i : ℕ, k+2 = 2 ^ i) →
      HabiroRing.eval (qPhase k 2) ((isPrimitiveRoot_qPhase_two k).isOfFinOrder (by omega)) x =
      HabiroRing.eval (qPhase k 2) ((isPrimitiveRoot_qPhase_two k).isOfFinOrder (by omega)) y) :
    x = y := by
  refine sub_eq_zero.mp <| HabiroRing.eq_zero_of_infinite_of_eval_eq_zero
    (K := ℂ) (S := Set.range fun i : ℕ => 2 ^ (i + b + 2)) one_pos ?_ ?_ ?_
  · exact Set.infinite_range_of_injective fun i j hij => by
      have h := Nat.pow_right_injective (show 2 ≤ 2 by decide) hij
      omega
  · rintro m ⟨i,rfl⟩
    exact ⟨2, i+b+2, Nat.prime_two, by omega, (one_mul _).symm⟩
  · rintro m ⟨i,rfl⟩
    let k := 2 ^ (i+b+2) - 2
    have hlt : i+b+2 < 2 ^ (i+b+2) := Nat.lt_two_pow_self
    have hk : k+2 = 2 ^ (i+b+2) := by unfold k; omega
    refine ⟨_, (isPrimitiveRoot_qPhase_two k).isOfFinOrder (by omega),
      (isPrimitiveRoot_qPhase_two k).eq_orderOf.symm.trans hk, ?_⟩
    rw [map_sub, h k (by omega) ⟨_,hk⟩, sub_self]

/-- Every sequence of integral polynomial coefficients yields a unique unified
element with the indicated quantum factorial values at all levels. -/
theorem existsUnique_eval_qFactorial (a : ℕ → ℤ[X]) :
    ∃! x : HabiroRing ℤ, ∀ k : ℕ,
      HabiroRing.eval (qPhase k 2) ((isPrimitiveRoot_qPhase_two k).isOfFinOrder (by omega)) x =
        ∑ i ∈ range (k+2), aeval (qPhase k 2) (a i) *
          ((1 - qPhase k 2) ^ i * qPhase k (∑ j ∈ range i, j) * (qFactorial k i : ℂ)) := by
  refine ⟨HabiroRing.ofSeries a, fun k => eval_ofSeries_qFactorial k a, fun y hy => ?_⟩
  exact eq_of_eval_qPhase_eq 0 fun k _ _ => (hy k).trans (eval_ofSeries_qFactorial k a).symm

end CatLib.SlTwo

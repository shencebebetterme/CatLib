/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:02:59 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.PentagonStep
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Checking pentagons with two free parameters

For partial reconstruction it is useful to retain indeterminates until
the last few equations. Each coefficient below is an integral linear
combination of monomials in `b`, its inverse and `c`, divided by one
common denominator. Checking a pentagon adds the integer coefficients
of each exponent pair. The result applies at every nonzero `b`.
-/

@[expose] public section
namespace FSymbol.LaurentTable
open Pentagon

/-- The term `(n,i,j)` represents `n * b ^ i * c ^ j`. -/
abbrev Term := ℤ × ℤ × ℕ
abbrev Polynomial := List Term

def coeff (k : ℤ × ℕ) (A : Polynomial) : ℤ :=
  (A.map fun t => if t.2 = k then t.1 else 0).sum

def vanishes (A : Polynomial) : Bool :=
  A.all fun t => coeff t.2 A == 0

def mul (A B : Polynomial) : Polynomial :=
  A.flatMap fun x => B.map fun y => (x.1 * y.1, x.2 + y.2)

def scale (d : ℤ) (A : Polynomial) : Polynomial :=
  A.map fun x => (d * x.1, x.2)

noncomputable def weight (b c : ℂ) (k : ℤ × ℕ) := b ^ k.1 * c ^ k.2

noncomputable def eval (b c : ℂ) (A : Polynomial) :=
  (A.map fun t => (t.1 : ℂ) * weight b c t.2).sum

variable {b c : ℂ} {A B : Polynomial}

private theorem expand (s : Finset (ℤ × ℕ)) (h : ∀ t ∈ A, t.2 ∈ s) :
    eval b c A = ∑ k ∈ s, (coeff k A : ℂ) * weight b c k := by
  induction A with
  | nil => simp [eval, coeff]
  | cons t A ih =>
    rw [List.forall_mem_cons] at h
    have d (k : ℤ × ℕ) : coeff k (t :: A) =
        (if t.2 = k then t.1 else 0) + coeff k A := by simp [coeff]
    simp only [d, Int.cast_add, add_mul, Finset.sum_add_distrib, ← ih h.2]
    simp [eval, apply_ite, ite_mul, h.1]

theorem eval_zero (h : vanishes A = true) : eval b c A = 0 := by
  rw [vanishes, List.all_eq_true] at h
  rw [expand (A.map Prod.snd).toFinset (fun t ht =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))]
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  simp [eq_of_beq (h a m)]

@[simp] theorem eval_append : eval b c (A ++ B) = eval b c A + eval b c B := by
  simp [eval]

@[simp] theorem eval_scale (d : ℤ) : eval b c (scale d A) = d * eval b c A := by
  induction A with
  | nil => simp [eval, scale]
  | cons x A ih =>
    simp only [eval, scale, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem eval_mul (hb : b ≠ 0) : eval b c (mul A B) = eval b c A * eval b c B := by
  induction A with
  | nil => simp [eval, mul]
  | cons x A ih =>
    rw [show mul (x :: A) B =
      (B.map fun y => (x.1 * y.1, x.2 + y.2)) ++ mul A B by simp [mul], eval_append, ih]
    have f : eval b c (B.map fun y => (x.1 * y.1, x.2 + y.2)) =
        x.1 * weight b c x.2 * eval b c B := by
      clear ih
      induction B with
      | nil => simp [eval]
      | cons y B j =>
        simp only [eval, List.map_cons, List.sum_cons] at j ⊢
        rw [j]
        simp only [weight, Prod.fst_add, Prod.snd_add, zpow_add₀ hb, pow_add, Int.cast_mul]
        ring
    rw [f, show eval b c (x :: A) = x.1 * weight b c x.2 + eval b c A by
      simp [eval], add_mul]

/-- A nonzero single term can be cancelled before specializing either parameter. -/
def cancellable : Polynomial → Bool
  | [t] => t.1 != 0
  | _ => false

theorem eval_ne (h : cancellable A = true) (hb : b ≠ 0) (hc : c ≠ 0) : eval b c A ≠ 0 := by
  match A with
  | [] => contradiction
  | [t] =>
    have ht : t.1 ≠ 0 := by simpa [cancellable] using h
    simp [eval,weight,ht,hc,zpow_ne_zero _ hb]
  | _ :: _ :: _ => contradiction

variable (d : ℕ) (T : Cell (Fin 5) → Polynomial)

def check (u : Entry (Fin 5)) : Bool :=
  let rhs (i : Fin 5) := mul (mul (T (u.long₁ i)) (T (u.long₂ i))) (T (u.long₃ i))
  vanishes (scale d (mul (T u.short₁) (T u.short₂)) ++
    scale (-1) (rhs 0 ++ rhs 1 ++ rhs 2 ++ rhs 3 ++ rhs 4))

variable {d T}

theorem holds {u : Entry (Fin 5)} (h : check d T u = true) (hb : b ≠ 0) (c : ℂ) :
    u.Holds (fun a => eval b c (T a) / d) := by
  have e := eval_zero (b := b) (c := c) h
  dsimp only at e
  simp only [eval_append, eval_scale, eval_mul hb, Int.cast_natCast, Int.cast_neg,
    Int.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at e
  rw [Entry.Holds, Fin.sum_univ_five]
  by_cases hd : (d : ℂ) = 0
  · simp [hd]
  field_simp
  linear_combination e

end FSymbol.LaurentTable

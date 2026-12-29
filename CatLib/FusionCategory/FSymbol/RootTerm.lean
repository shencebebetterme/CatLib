/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:09:44 +08:00
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-! # Integral monomials for associator calculations

The coefficientwise identities hold in the group ring of a cyclic group.
Evaluation therefore also covers nonprimitive roots of the same order.
-/

@[expose] public section
namespace FSymbol

/-- A multiple of a basis vector of the integral group ring of `ℤ/m`. -/
structure RootTerm (m : ℕ) where
  n : ℤ
  p : Fin m
deriving DecidableEq

namespace RootTerm

variable {m : ℕ}

def mul [NeZero m] (a b : RootTerm m) : RootTerm m := ⟨a.n * b.n, a.p + b.p⟩
def bar [NeZero m] (a : RootTerm m) : RootTerm m := ⟨a.n, -a.p⟩
def coeff (a : RootTerm m) (i : Fin m) : ℤ := if a.p = i then a.n else 0

noncomputable def eval (z : ℂ) (a : RootTerm m) : ℂ := a.n * z ^ a.p.val
@[simp] theorem eval_one (a : RootTerm m) : eval 1 a = a.n := by simp [eval]

@[simp] theorem eval_mk (z : ℂ) (n : ℤ) (p : Fin m) : eval z ⟨n,p⟩ = n * z ^ p.val := rfl

@[simp] theorem bar_mk [NeZero m] (n : ℤ) (p : Fin m) :
    bar (⟨n,p⟩ : RootTerm m) = ⟨n,-p⟩ := rfl

theorem eval_mul [NeZero m] {z : ℂ} (hz : z ^ m = 1) (a b : RootTerm m) :
    eval z (a.mul b) = eval z a * eval z b := by
  have h (t : ℕ) : z ^ (t % m) = z ^ t := by
    conv_rhs => rw [← Nat.mod_add_div t m, pow_add, pow_mul, hz, one_pow, mul_one]
  simp only [eval, mul, Fin.val_add, Int.cast_mul, h, pow_add]
  ring

theorem eval_sum (z : ℂ) (a : RootTerm m) :
    eval z a = ∑ i : Fin m, (a.coeff i : ℂ) * z ^ i.val := by
  simp [coeff, eval, ite_mul]

end RootTerm
end FSymbol

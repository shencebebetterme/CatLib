/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:44:26 +08:00
-/
module

public import CatLib.Models.RepS3.Recoupling
public import CatLib.FusionCategory.FSymbol.Normalized
public import CatLib.FusionCategory.FSymbol.Hexagon

/-! # Three associators for the representation ring of S₃

We use the label order of the orthogonal model, with the sign at 1 and
the plane at 2. All entries of twice the associator and all entries of the
braiding are integer multiples of powers of a cube root. Keeping this
arithmetic over the integers allows a single verification for all roots,
including 1.
-/

@[expose] public section
namespace CatLib.RepS3
open FSymbol

/-- A cube root, including the trivial one. -/
abbrev Phase := {z : ℂ // z ^ 3 = 1}

theorem phase_ne_zero (z : Phase) : z.val ≠ 0 := by
  intro h
  have := z.property
  simp [h] at this

/-- Multiplicity-free fusion of the trivial, sign and plane labels. -/
abbrev N (a b c : Fin 3) : Prop := Orthogonal.allows a b c

theorem unit_left : ∀ a b, N 0 a b ↔ a = b := by decide
theorem unit_right : ∀ a b, N a 0 b ↔ a = b := by decide
theorem symm : ∀ a b c, N a b c → N b a c := by decide

namespace Symbols

abbrev Table := Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ
abbrev Cross := Fin 3 → Fin 3 → Fin 3 → ℂ

/-- A single integral monomial, with exponent taken modulo three. -/
structure Term where
  n : ℤ
  p : Fin 3
deriving DecidableEq

namespace Term

def mul (a b : Term) : Term := ⟨a.n * b.n, a.p + b.p⟩
def bar (a : Term) : Term := ⟨a.n, -a.p⟩
def coeff (a : Term) (i : Fin 3) : ℤ := if a.p = i then a.n else 0

/-- An equality in the integral group ring, with at most three summands. -/
def Check (a : Term) (f : Fin 3 → Term) : Prop :=
  ∀ i, a.coeff i = (f 0).coeff i + (f 1).coeff i + (f 2).coeff i

instance (a : Term) (f : Fin 3 → Term) : Decidable (Check a f) := by
  unfold Check
  infer_instance

noncomputable def eval (z : ℂ) (a : Term) : ℂ := a.n * z ^ a.p.val

theorem eval_mul {z : ℂ} (hz : z ^ 3 = 1) (a b : Term) :
    eval z (a.mul b) = eval z a * eval z b := by
  have h (m : ℕ) : z ^ (m % 3) = z ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul, hz, one_pow, mul_one]
  simp only [eval, mul, Fin.val_add, Int.cast_mul, h, pow_add]
  ring

theorem eval_sum (z : ℂ) (a : Term) :
    eval z a = ∑ i : Fin 3, (a.coeff i : ℂ) * z ^ i.val := by
  simp [coeff, eval, ite_mul]

theorem Check.eval_eq {a : Term} {f : Fin 3 → Term} (h : Check a f) (z : ℂ) :
    eval z a = ∑ i, eval z (f i) := by
  rw [Fin.sum_univ_three]
  simp only [eval_sum, show ∀ i, a.coeff i = _ from h, Int.cast_add, add_mul,
    Finset.sum_add_distrib]

end Term

/-- Numerators in the three-dimensional block. In this gauge the last
column is twice the last row. -/
def plane (x y : Fin 3) : Term :=
  if x = 2 then
    if y = 2 then ⟨0,0⟩ else ⟨if y = 0 then 1 else -1,1⟩
  else if y = 2 then ⟨if x = 0 then 2 else -2,1⟩
  else ⟨1,0⟩

/-- Twice the associator. A sign occurs on the plane output of any triple
with one sign and two planes. -/
def numerator (a b c t x y : Fin 3) : Term :=
  if Orthogonal.paths a b c t x y then
    if a = 2 ∧ b = 2 ∧ c = 2 then
      if t = 2 then plane x y else ⟨if t = 0 then 2 else -2,1⟩
    else if t = 2 ∧ a.val + b.val + c.val = 5 then ⟨-2,0⟩
    else ⟨2,0⟩
  else ⟨0,0⟩

/-- The forward associator coefficient with left label x and right label y. -/
noncomputable def symbol (z : ℂ) : Table :=
  fun a b c t x y => Term.eval z (numerator a b c t x y) / 2

/-- Inverting the associator reverses the three input labels and conjugates
the cube root. -/
noncomputable def inverse (z : ℂ) : Table :=
  fun a b c t y x => Term.eval z (numerator c b a t y x).bar / 2

/-- The scalar on an admissible crossing. -/
def crossing (a b c : Fin 3) : Term :=
  if N a b c then
    if a = 2 ∧ b = 2 then
      if c = 2 then ⟨1,1⟩ else ⟨if c = 0 then 1 else -1,2⟩
    else if a.val + b.val = 3 then ⟨-1,0⟩
    else ⟨1,0⟩
  else ⟨0,0⟩

noncomputable def exchange (z : ℂ) : Cross :=
  fun a b c => Term.eval z (crossing a b c)

theorem supported (z : ℂ) : Supported N (symbol z) := by
  intro a b c t x y h
  by_contra hn
  have hn' : Orthogonal.paths a b c t x y = false := by
    simpa only [N,Orthogonal.paths,Bool.eq_false_iff,ne_eq,Bool.and_eq_true,and_assoc] using hn
  simp [symbol, numerator, hn', Term.eval] at h

theorem normalized (z : ℂ) : Normalized N 0 (symbol z) := by
  have h : ∀ a c t, N a c t → numerator a 0 c t a c = ⟨2,0⟩ := by decide
  intro a c t ht
  norm_num [symbol, h a c t ht, Term.eval]

theorem symbol_phase (z : ℂ) : symbol z 2 2 2 0 2 2 = z := by
  change Term.eval z ⟨2,1⟩ / 2 = z
  norm_num [Term.eval]

theorem exchange_phase (z : ℂ) : exchange z 2 2 2 = z := by
  change Term.eval z ⟨1,1⟩ = z
  norm_num [Term.eval]

end Symbols
end CatLib.RepS3

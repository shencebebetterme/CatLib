/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:42:32 +08:00
-/
module

public import CatLib.NumberTheory.Cyclotomic24

/-! # Sparse arithmetic for Gaussian multiples of one square root

Intermediate recoupling contractions often have one common radical
among 1, √2, √3 and √6. Keeping a pair of integer coefficients with a
radical label avoids expanding all eight coordinates. Sums with unequal
radicals still use the full numerator. Equality checks are sound by
evaluation into the same complex field.
-/

@[expose] public section
namespace CatLib.Cyclotomic24

inductive Radical where
  | one | two | three | six
  deriving DecidableEq

namespace Radical

def basis : Radical → Quad
  | .one => 1
  | .two => ⟨0, 1, 0, 0⟩
  | .three => ⟨0, 0, 1, 0⟩
  | .six => ⟨0, 0, 0, 1⟩

def product : Radical → Radical → Radical
  | .one, x | x, .one => x
  | .two, .three | .three, .two => .six
  | .two, .six | .six, .two => .three
  | .three, .six | .six, .three => .two
  | _, _ => .one

def factor : Radical → Radical → ℤ
  | .two, .two | .two, .six | .six, .two => 2
  | .three, .three | .three, .six | .six, .three => 3
  | .six, .six => 6
  | _, _ => 1

theorem basis_product (a b : Radical) :
    a.basis.val * b.basis.val = a.factor b * (a.product b).basis.val := by
  rw [← Quad.mul, ← Quad.scal]
  apply congrArg Quad.val
  cases a <;> cases b <;> decide +kernel

end Radical

inductive Sparse where
  | zero
  | term (i : Radical) (a b : ℤ)
  | dense (x : Numerator)
  deriving DecidableEq

namespace Sparse

instance : Zero Sparse := ⟨zero⟩

def expand : Sparse → Numerator
  | .zero => 0
  | .term i a b => (i.basis.scale a, i.basis.scale b)
  | .dense x => x

noncomputable def val (x : Sparse) : ℂ := value x.expand

@[simp] theorem val_zero : val 0 = 0 := value_zero
@[simp] theorem val_term (i : Radical) (a b : ℤ) :
    val (.term i a b) = (a + b * Complex.I) * i.basis.val := by
  simp only [val, expand, value, Quad.scal]
  ring

def single (i : Radical) (a b : ℤ) : Sparse :=
  if a = 0 ∧ b = 0 then .zero else .term i a b

@[simp] theorem val_single (i : Radical) (a b : ℤ) :
    val (single i a b) = (a + b * Complex.I) * i.basis.val := by
  unfold single
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := h
    exact val_zero.trans (by simp)
  · exact val_term i a b

def plus : Sparse → Sparse → Sparse
  | .zero, x | x, .zero => x
  | .term i a b, .term j c d => if i = j then single i (a + c) (b + d)
      else .dense (expand (.term i a b) + expand (.term j c d))
  | x, y => .dense (expand x + expand y)

instance : Add Sparse := ⟨plus⟩

@[simp] theorem val_add (x y : Sparse) : val (x + y) = val x + val y := by
  change val (plus x y) = _
  cases x <;> cases y
  case term.term i a b j c d =>
    rw [plus]
    split
    · next h =>
      subst h
      simp only [val_single, val_term, Int.cast_add]
      ring
    · exact value_add (expand (.term i a b)) (expand (.term j c d))
  all_goals simp [plus, val, expand]

def multiply : Sparse → Sparse → Sparse
  | .zero, _ | _, .zero => .zero
  | .term i a b, .term j c d =>
    single (i.product j) ((a*c - b*d) * i.factor j) ((a*d + b*c) * i.factor j)
  | x, y => .dense (times x.expand y.expand)

@[simp] theorem val_multiply (x y : Sparse) : val (multiply x y) = val x * val y := by
  cases x <;> cases y
  case term.term i a b j c d =>
    simp only [multiply, val_single, val_term, Int.cast_mul, Int.cast_add, Int.cast_sub]
    rw [mul_mul_mul_comm (_ + _) i.basis.val (_ + _) j.basis.val, Radical.basis_product]
    linear_combination - (b : ℂ) * d * i.factor j * (i.product j).basis.val * Complex.I_sq
  all_goals simp [multiply, val, expand]

def conj : Sparse → Sparse
  | .zero => .zero
  | .term i a b => .term i a (-b)
  | .dense x => .dense (conjugate x)

@[simp] theorem val_conj (x : Sparse) : val (conj x) = star (val x) := by
  cases x with
  | zero => exact val_zero.trans (by rw [show val .zero = 0 from val_zero, star_zero])
  | term i a b => simp [conj, star_mul']
  | dense x => exact value_conjugate x

end Sparse
end CatLib.Cyclotomic24

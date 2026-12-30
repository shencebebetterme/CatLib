/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:03:35 +08:00
-/
module

public import CatLib.NumberTheory.TwelfthRoots.Polynomial
public import Mathlib.Data.List.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Reduction of phase powers and an arbitrary quadratic parameter

Powers of a root of any monic quadratic over the integers are reduced
by the same recurrence. A certificate works for either root.
-/

@[expose] public section
namespace CatLib.TwelfthRoot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000


/-- A monic quadratic relation in the form d² = a + b d. -/
structure Quadratic where
  constant : ℤ
  linear : ℤ

namespace Quadratic
variable (q : Quadratic)

def Holds (d : ℂ) : Prop := d * d = q.constant + q.linear * d

/-- Coordinates of dⁿ in the spanning family (1,d), computed integrally.
No irreducibility assumption is needed. -/
def coords : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let v := coords n
    (q.constant * v.2, v.1 + q.linear * v.2)

theorem powers (d : ℂ) (h : q.Holds d) (n : ℕ) :
    d ^ n = (q.coords n).1 + (q.coords n).2 * d := by
  induction n with
  | zero => simp [coords]
  | succ n ih =>
    rw [pow_succ,ih,coords]
    dsimp only
    push_cast
    unfold Holds at h
    linear_combination (q.coords n).2 * h

end Quadratic

namespace Term

def ordered (u : Term) : Term := { u with vars := u.vars.insertionSort (· ≤ ·) }

def half (u : Term) : Term :=
  let n := u.rot % 12
  if n < 6 then { u with rot := n }
  else ⟨-u.coeff,n-6,u.scalar,u.vars⟩

def rotate (u : Term) : List Term :=
  if 4 ≤ u.rot then
    [{ u with rot := u.rot - 2 },{ u with coeff := -u.coeff, rot := u.rot - 4 }]
  else [u]

def quadratic (q : Quadratic) (u : Term) : List Term :=
  if u.scalar < 2 then [u] else
    let v := q.coords u.scalar
    [{u with coeff := u.coeff * v.1,scalar := 0},{u with coeff := u.coeff * v.2,scalar := 1}]

def reduce (q : Quadratic) (u : Term) : List Term :=
  u.ordered.half.rotate.flatMap (quadratic q)

variable (d : ℂ) (f : ℕ → ℂ)

theorem eval_ordered (u : Term) : u.ordered.eval d f = u.eval d f := by
  simp only [ordered,eval,((List.perm_insertionSort (· ≤ ·) u.vars).map f).prod_eq]

theorem eval_half (u : Term) : u.half.eval d f = u.eval d f := by
  unfold half
  dsimp only
  split
  · simp only [eval,mod]
  next h =>
    have v : phase u.rot = -phase (u.rot % 12 - 6) := by
      have a := add (u.rot % 12 - 6) 6
      rw [Nat.sub_add_cancel (le_of_not_gt h),mod,sixth,mul_neg_one] at a
      exact a
    simp [eval,v]

theorem eval_rotate (u : Term) : (u.rotate.map (eval d f)).sum = u.eval d f := by
  unfold rotate
  split
  · next h =>
      have a : phase u.rot = phase (u.rot - 2) - phase (u.rot - 4) := by
        have v := add (u.rot - 4) 4
        rw [Nat.sub_add_cancel h,fourth,mul_sub,← add,mul_one,
          show u.rot - 4 + 2 = u.rot - 2 by omega] at v
        exact v
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval,a,Int.cast_neg]
      ring
  simp

variable (q : Quadratic) (hd : q.Holds d)
include hd

theorem eval_quadratic (u : Term) :
    ((u.quadratic q).map (eval d f)).sum = u.eval d f := by
  unfold quadratic
  split
  · simp
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval,
    q.powers d hd u.scalar,Int.cast_mul,pow_zero,pow_one]
  ring

theorem eval_reduce (u : Term) : ((u.reduce q).map (eval d f)).sum = u.eval d f := by
  rw [← eval_ordered d f u,← eval_half d f u.ordered,← eval_rotate]
  change (List.map _ (List.flatMap (quadratic q) u.ordered.half.rotate)).sum = _
  generalize u.ordered.half.rotate = l
  induction l <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.map_append,
    List.map_cons,List.sum_append,List.sum_cons,eval_quadratic d f q hd]

end Term

namespace Poly

def reduce (q : Quadratic) (p : Poly) : Poly := ⟨p.terms.flatMap (Term.reduce q)⟩

theorem eval_reduce (d : ℂ) (f : ℕ → ℂ) (q : Quadratic) (hd : q.Holds d) (p : Poly) :
    (p.reduce q).eval d f = p.eval d f := by
  unfold eval reduce
  induction p.terms <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.map_append,
    List.map_cons,List.sum_append,List.sum_cons,Term.eval_reduce d f q hd]

end Poly
end CatLib.TwelfthRoot

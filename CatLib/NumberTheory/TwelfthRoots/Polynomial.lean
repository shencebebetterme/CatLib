/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:02:33 +08:00
-/
module

public import CatLib.NumberTheory.TwelfthRoots
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! # Sparse scalar polynomials over the twelfth roots of unity

Use uncollected terms during substitution. The two distinguished factors
are a phase and an additional scalar. Variables have natural number indices.
-/

@[expose] public section
namespace CatLib.TwelfthRoot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000


structure Term where
  coeff : ℤ
  rot : ℕ
  scalar : ℕ
  vars : List ℕ

namespace Term

def mul (u v : Term) : Term :=
  ⟨u.coeff * v.coeff,u.rot + v.rot,u.scalar + v.scalar,u.vars ++ v.vars⟩

def neg (u : Term) : Term := { u with coeff := -u.coeff }

variable (d : ℂ) (f : ℕ → ℂ)

noncomputable def eval (u : Term) : ℂ :=
  u.coeff * phase u.rot * d ^ u.scalar * (u.vars.map f).prod

@[simp] theorem eval_mul (u v : Term) : (u.mul v).eval d f = u.eval d f * v.eval d f := by
  simp only [eval,mul,Int.cast_mul,add,pow_add,List.map_append,List.prod_append]
  ac_rfl

@[simp] theorem eval_neg (u : Term) : u.neg.eval d f = -u.eval d f := by
  simp [neg,eval]

end Term

structure Poly where
  terms : List Term

namespace Poly

instance : Zero Poly := ⟨⟨[]⟩⟩
instance : Add Poly := ⟨fun p q => ⟨p.terms ++ q.terms⟩⟩
instance : Neg Poly := ⟨fun p => ⟨p.terms.map Term.neg⟩⟩
instance : Sub Poly := ⟨fun p q => p + -q⟩
instance : Mul Poly := ⟨fun p q =>
  ⟨p.terms.flatMap fun a => q.terms.map a.mul⟩⟩

def atom (n m : ℕ) : Poly := ⟨[⟨1,n,m,[]⟩]⟩
def var (n i : ℕ) : Poly := ⟨[⟨1,n,0,[i]⟩]⟩
def int (z : ℤ) : Poly := ⟨[⟨z,0,0,[]⟩]⟩

variable (d : ℂ) (f : ℕ → ℂ)

noncomputable def eval (p : Poly) : ℂ := (p.terms.map (Term.eval d f)).sum

@[simp] theorem eval_zero : eval d f 0 = 0 := rfl

@[simp] theorem eval_add (u v : Poly) :
    eval d f (u + v) = eval d f u + eval d f v := by
  change ((u.terms ++ v.terms).map _).sum = _
  rw [List.map_append,List.sum_append]
  rfl

@[simp] theorem eval_neg (u : Poly) : eval d f (-u) = -eval d f u := by
  change ((u.terms.map Term.neg).map _).sum = _
  obtain ⟨l⟩ := u
  induction l <;> simp_all [eval,add_comm]

@[simp] theorem eval_sub (u v : Poly) :
    eval d f (u - v) = eval d f u - eval d f v := by
  change eval d f (u + -v) = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

private theorem eval_row (x : Term) (l : List Term) :
    ((l.map x.mul).map (Term.eval d f)).sum =
      x.eval d f * (l.map (Term.eval d f)).sum := by
  induction l <;> simp_all [mul_add]

@[simp] theorem eval_mul (u v : Poly) :
    eval d f (u * v) = eval d f u * eval d f v := by
  obtain ⟨l⟩ := u
  change ((l.flatMap fun x => v.terms.map x.mul).map (Term.eval d f)).sum =
    (l.map (Term.eval d f)).sum * (v.terms.map (Term.eval d f)).sum
  induction l <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.map_append,
    List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    zero_mul,eval_row,add_mul]

@[simp] theorem eval_atom (n m : ℕ) : eval d f (atom n m) = phase n * d ^ m := by
  simp [eval,atom,Term.eval]

@[simp] theorem eval_var (n i : ℕ) : eval d f (var n i) = phase n * f i := by
  simp [eval,var,Term.eval]

@[simp] theorem eval_int (z : ℤ) : eval d f (int z) = z := by simp [eval,int,Term.eval]

end Poly
end CatLib.TwelfthRoot

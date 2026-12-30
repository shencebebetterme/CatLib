/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:12:56 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Polynomials

/-! # Certified elimination of linear constraints -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Ninth Row

/-- A solved variable, certified by a linear combination of the input
equations. The positive multiplier is stored minus one. -/
structure Replacement where
  index : ℕ
  rhs : LRow
  multiple : ℕ
  weights : LRow

def Replacement.difference (a : Replacement) : LRow :=
  (a.index,const 1) :: scale (const (-1)) a.rhs

def Replacement.good (f : ℕ → LRow) (a : Replacement) : Bool :=
  check (scale (const (a.multiple.succ:ℤ)) a.difference ++ combine f a.weights)

def assign (i : ℕ) : List Replacement → LRow
  | [] => [(i,const 1)]
  | a::r => if i = a.index then a.rhs else assign i r

/-- Sparse elimination data. There is no rank assumption on the rows.
The proof checks each claimed forced value against actual equations. -/
structure Elimination where
  solved : List Replacement

namespace Elimination
variable (e : Elimination)

/-- A sample of the three linear families. Entries 0 to 47
and 48 to 95 use the lexicographic order of the four copy indices
and the free final charge. Entries 96 to 99 are the four cap equations
at the trivial character. No completeness of this sample is needed. -/
def sample (n : ℕ) : Linear :=
  let (g,d,e,f,p) := unpack n
  if n < 48 then .capTurn (0,d) (0,e) (0,f) (g,p)
  else if n < 96 then .cupTurn (0,d) (0,e) (0,f) (g,p)
  else .cap (0,f) (0,p)

def source (c : Choice) (i : ℕ) : LRow := c.line (sample i)

def forms (i : ℕ) : LRow := assign i e.solved

def valid (c : Choice) : Bool := e.solved.all (Replacement.good (source c))

def quadratic (c : Choice) (u : Quad) : QRow := substitute e.forms (c.quad u)

variable {R : Data} {c : Choice} {η : ℂ} (h : Positioned R c η)
include h

private theorem forced (a : Replacement) (t : a.good (source c)) :
    dot (zeta R) η (point R) a.rhs = point R a.index := by
  have v (i) : dot (zeta R) η (point R) (source c i) = 0 := h.line_eq _
  have q := Row.conclusion h.roots _ _ v a.difference a.multiple a.weights t
  rw [Replacement.difference,dot_cons,dot_scale _ h.roots,value_const,value_const] at q
  norm_num at q
  linear_combination -q

theorem forms_eq (t : e.valid c) (i : ℕ) :
    dot (zeta R) η (point R) (e.forms i) = point R i := by
  unfold valid at t
  unfold forms
  generalize e.solved = r at *
  induction r with
  | nil => simp [assign]
  | cons a r ih =>
    simp only [List.all_cons,Bool.and_eq_true] at t
    rw [assign]
    split
    · next b => subst i; exact forced h a t.1
    exact ih t.2

theorem quadratic_eq (t : e.valid c) (u : Quad) :
    dot (zeta R) η (product (point R)) (e.quadratic c u) = 0 := by
  rw [quadratic,eval_substitute _ h.roots _ (e.forms_eq h t),h.quad_eq]

end Elimination

end CatLib.IzumiXu.Classification.Double

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:04:46 +08:00
-/
module

public import CatLib.NumberTheory.TwelfthRoots.BasisReduction

/-! # Exact cancellation of sparse terms

The numeric key is used only to order terms. Coefficients are added only
after comparing all exponents and all variable indices for equality. No
injectivity hypothesis on the ordering key is required.
-/

@[expose] public section
namespace CatLib.TwelfthRoot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000


namespace Term

def key (x : Term) : ℕ :=
  (x.vars.foldl (fun n i => n * 256 + i + 1) 0 * 2 + x.scalar) * 4 + x.rot

def like (x y : Term) : Bool := x.rot == y.rot && x.scalar == y.scalar && x.vars == y.vars

/-- Sum neighboring coefficients, checking each completed sum. -/
def collect (x : Term) : List Term → Bool
  | [] => x.coeff == 0
  | y :: l =>
      if x.like y then collect { y with coeff := x.coeff + y.coeff } l
      else (x.coeff == 0) && collect y l

variable (d : ℂ) (f : ℕ → ℂ)

private theorem eval_like {x y : Term} (h : x.like y) :
    ({y with coeff := x.coeff + y.coeff} : Term).eval d f = x.eval d f + y.eval d f := by
  obtain ⟨⟨a,b⟩,c⟩ : (x.rot = y.rot ∧ x.scalar = y.scalar) ∧ x.vars = y.vars := by
    simpa only [like,Bool.and_eq_true,beq_iff_eq] using h
  simp only [eval,a,b,c,Int.cast_add,add_mul]

theorem eval_collect (x : Term) (l : List Term) (h : x.collect l) :
    x.eval d f + (l.map (eval d f)).sum = 0 := by
  induction l generalizing x with
  | nil =>
    have w : x.coeff = 0 := by simpa [collect] using h
    simp [eval,w]
  | cons y l ih =>
    rw [List.map_cons,List.sum_cons]
    rw [collect] at h
    split at h
    · next a =>
        rw [← add_assoc,← eval_like d f a]
        exact ih _ h
    obtain ⟨k,m⟩ := Bool.and_eq_true _ _ |>.mp h
    have w : x.eval d f = 0 := by simp [eval,eq_of_beq k]
    rw [w,zero_add]
    exact ih _ m

def cancels (l : List Term) : Bool :=
  match l.insertionSort (fun x y => x.key ≤ y.key) with
  | [] => true
  | x :: t => x.collect t

theorem eval_cancels (l : List Term) (h : cancels l) : (l.map (eval d f)).sum = 0 := by
  unfold cancels at h
  rw [← ((List.perm_insertionSort (fun x y : Term => x.key ≤ y.key) l).map (eval d f)).sum_eq]
  generalize l.insertionSort (fun x y => x.key ≤ y.key) = w at h ⊢
  cases w with
  | nil => simp
  | cons x t =>
    rw [List.map_cons,List.sum_cons]
    exact eval_collect d f x t h


/-- Partition large rows by a few bits before sorting. The two recursive
checks sum complementary sublists, regardless of collisions. -/
def buckets : ℕ → List Term → Bool
  | 0,l => cancels l
  | n+1,l =>
      let p := fun x : Term => (x.key % 8191).testBit n
      buckets n (l.filter p) && buckets n (l.filter fun x => !p x)

theorem eval_buckets (n : ℕ) (l : List Term) (h : buckets n l) :
    (l.map (eval d f)).sum = 0 := by
  induction n generalizing l with
  | zero => exact eval_cancels d f l h
  | succ n ih =>
    let p := fun x : Term => (x.key % 8191).testBit n
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (show
      buckets n (l.filter p) && buckets n (l.filter fun x => !p x) from h)
    rw [← ((List.filter_append_perm p l).map (eval d f)).sum_eq,List.map_append,List.sum_append,
      ih _ a,ih _ b,zero_add]

end Term

namespace Poly

def cancels (q : Quadratic) (p : Poly) : Bool :=
  let l := (p.reduce q).terms
  Term.buckets (if l.length < 64 then 0 else if l.length < 300 then 4 else 8) l

theorem eval_eq_zero (d : ℂ) (f : ℕ → ℂ) (q : Quadratic) (hd : q.Holds d)
    (p : Poly) (h : p.cancels q) : p.eval d f = 0 := by
  rw [← eval_reduce d f q hd]
  exact Term.eval_buckets d f (if (p.reduce q).terms.length < 64 then 0 else
    if (p.reduce q).terms.length < 300 then 4 else 8) _ h

end Poly
end CatLib.TwelfthRoot

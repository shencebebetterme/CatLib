/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:48:55 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Dimensions

/-! # Enumerating the two integral character rows using the trace congruence -/

@[expose] public section
namespace CatLib.IsNearIntegralAt.Eight
set_option maxHeartbeats 1500000

structure Entry where
  d : ℤ
  p : ℤ
  q : ℤ
  deriving DecidableEq, Repr

def interval (r : ℤ) : List ℤ :=
  let a := r.toNat.sqrt
  (List.range (2*a+1)).map fun (i : ℕ) => (i : ℤ) - a

theorem interval_complete {z r : ℤ} (h : z*z ≤ r) : z ∈ interval r := by
  have t : z.natAbs ≤ r.toNat.sqrt := by
    rw [Nat.le_sqrt,← Int.natAbs_mul]
    have := mul_self_nonneg z
    omega
  exact List.mem_map.mpr ⟨(z + r.toNat.sqrt).toNat,List.mem_range.mpr (by omega),by omega⟩

def Entry.res (a : Sizes) (e : Entry) := e.d + a.b * e.p + a.c * e.q
def Entry.lin (e : Entry) := 2 * e.d + e.p + e.q
def Entry.valid (a : Sizes) (e : Entry) : Bool :=
  decide ((e.d ≠ 1 ∨ (e.p*e.p = 1 ∧ e.q*e.q = 1)) ∧
    2 * e.res a % a.t = 0 ∧ 2 * e.res a ≤ a.t * (e.d + e.p + e.q))

def rows (a : Sizes) : List ℤ → ℤ → ℤ → List (List Entry)
  | [], r, s => if r = 0 ∧ s = 0 then [[]] else []
  | d::L, r, s =>
    (interval r).flatMap fun p =>
      (interval s).flatMap fun q =>
        let e := Entry.mk d p q
        if e.valid a then
          (rows a L (r-p*p) (s-q*q)).map (e :: ·)
        else []

def Entry.pp (e : Entry) := e.p*e.p
def Entry.qq (e : Entry) := e.q*e.q

theorem rows_complete (a : Sizes) (L : List Entry) (h : ∀ e ∈ L, e.valid a = true) :
    L ∈ rows a (L.map Entry.d) (weight Entry.pp L) (weight Entry.qq L) := by
  induction L with
  | nil => simp [rows]
  | cons e L ih =>
    have p := weight_nonneg Entry.pp L (fun i _ => mul_self_nonneg i.p)
    have q := weight_nonneg Entry.qq L (fun i _ => mul_self_nonneg i.q)
    rw [List.map_cons,weight_cons,weight_cons,rows]
    refine List.mem_flatMap.mpr ⟨e.p,interval_complete (le_add_of_nonneg_right p),
      List.mem_flatMap.mpr ⟨e.q,interval_complete (le_add_of_nonneg_right q),?_⟩⟩
    change e :: L ∈ if e.valid a then
      (rows a (L.map Entry.d) (e.pp + weight Entry.pp L - e.pp)
        (e.qq + weight Entry.qq L - e.qq)).map (e :: ·) else []
    rw [ite_eq_left (h e (by simp)),add_sub_cancel_left,add_sub_cancel_left]
    exact List.mem_map.mpr ⟨L,ih fun i hi => h i (by simp [hi]),rfl⟩

def Entry.dp (e : Entry) := e.d*e.p
def Entry.dq (e : Entry) := e.d*e.q
def Entry.pq (e : Entry) := e.p*e.q

def orthogonal (L : List Entry) : Bool :=
  decide (weight Entry.dp L = -1 ∧ weight Entry.dq L = -1 ∧ weight Entry.pq L = -1)

def tables : List (Sizes × List Entry) :=
  possibilities.flatMap fun (a,D) =>
    if a.b = a.c then [] else
      ((rows a D (a.total / a.b - 1) (a.total / a.c - 1)).filter orthogonal).map (a,·)

end CatLib.IsNearIntegralAt.Eight

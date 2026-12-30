/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:10:03 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.QuadraticRows

/-! # Substitution in sparse quadratic equations -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Ninth Row

def monomial (i j : ℕ) : ℕ × ℕ := if i ≤ j then (i,j) else (j,i)

def timesVar (i : ℕ) (a : Coeff) (q : LRow) : QRow :=
  q.map fun (j,b) => (monomial i j,a ⊛ b)

def timesRow (q : LRow) : LRow → QRow
  | [] => []
  | (i,a)::r => timesVar i a q ++ timesRow q r

def substitute (forms : ℕ → LRow) (p : QRow) : QRow :=
  combine (fun k => timesRow (forms k.1) (forms k.2)) p

variable {z η : ℂ} (x : ℕ → ℂ) (h : Roots z η)

theorem eval_monomial (i j : ℕ) : product x (monomial i j) = x i * x j := by
  rw [monomial]; split
  · rfl
  · exact mul_comm _ _

include h

theorem eval_timesVar (i : ℕ) (a : Coeff) (q : LRow) :
    dot z η (product x) (timesVar i a q) = value z η a * x i * dot z η x q := by
  induction q with
  | nil => simp [timesVar]
  | cons u r ih =>
    rcases u with ⟨j,b⟩
    change dot _ _ _ ((monomial i j,a ⊛ b)::timesVar i a r) = _
    rw [dot_cons,dot_cons,eval_monomial,ih,value_times h]
    ring

theorem eval_timesRow (p q : LRow) :
    dot z η (product x) (timesRow p q) = dot z η x p * dot z η x q := by
  induction q with
  | nil => simp [timesRow]
  | cons u r ih =>
    rcases u with ⟨j,b⟩
    rw [timesRow,dot_append,eval_timesVar x h,ih,dot_cons]
    ring

theorem eval_substitute (forms : ℕ → LRow)
    (e : ∀ i, dot z η x (forms i) = x i) (p : QRow) :
    dot z η (product x) (substitute forms p) = dot z η (product x) p := by
  unfold substitute
  rw [dot_combine _ h]
  congr 1
  funext u
  rw [eval_timesRow x h,e,e]
  rfl

/-- Verify a row identity by clearing the positive integer multiplier. -/
theorem Row.conclusion {α β : Type} [DecidableEq α] (w : α → ℂ)
    (f : β → Row α) (q : ∀ i, dot z η w (f i) = 0)
    (target : Row α) (d : ℕ) (weights : Row β)
    (ok : check (scale (const (d.succ:ℤ)) target ++ combine f weights)) :
    dot z η w target = 0 := by
  have t := checked (z:=z) (η:=η) w ok
  rw [dot_append,dot_scale w h,value_const,vanishes w h f q,add_zero,Int.cast_natCast] at t
  exact (mul_eq_zero.mp t).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end CatLib.IzumiXu.Classification.Double

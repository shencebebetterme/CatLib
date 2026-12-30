/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:06:33 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.NinthRoot

/-! # Checking sparse coefficient identities by collection -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Ninth

/-- Sparse coefficient rows. The index type can also be a set of monomials. -/
abbrev Row (α : Type) := List (α × Coeff)

namespace Row
variable {α : Type}

def dot (z η : ℂ) (x : α → ℂ) : Row α → ℂ
  | [] => 0
  | (i,a)::r => value z η a * x i + dot z η x r

def term (i : α) (a : Coeff) : Row α := if a = 0 then [] else [(i,a)]

def scale (a : Coeff) (r : Row α) : Row α := r.map fun (i,b) => (i,a ⊛ b)

def combine {β : Type} (f : β → Row α) : List (β × Coeff) → Row α
  | [] => []
  | (i,a)::p => scale a (f i) ++ combine f p

variable {z η : ℂ} (x : α → ℂ) (p : Roots z η)

@[simp] theorem dot_nil : dot z η x [] = 0 := by rfl
@[simp] theorem dot_cons (i : α) (a : Coeff) (r : Row α) :
    dot z η x ((i,a)::r) = value z η a * x i + dot z η x r := by rfl

theorem dot_term (i : α) (a : Coeff) : dot z η x (term i a) = value z η a * x i := by
  rw [term]; split
  · next e => simp [e]
  · simp

theorem dot_append (r s : Row α) :
    dot z η x (r ++ s) = dot z η x r + dot z η x s := by
  induction r with
  | nil => simp
  | cons u t ih =>
    rcases u with ⟨i,a⟩
    simp [ih,add_assoc]

include p

theorem dot_scale (a : Coeff) (r : Row α) :
    dot z η x (scale a r) = value z η a * dot z η x r := by
  induction r with
  | nil => simp [scale]
  | cons u t ih =>
    rcases u with ⟨i,b⟩
    change dot _ _ _ ((i,a ⊛ b)::scale a t) = _
    rw [dot_cons,dot_cons,ih,value_times p,mul_add,mul_assoc]

theorem dot_combine {β : Type} (f : β → Row α) (r : Row β) :
    dot z η x (combine f r) = dot z η (fun i => dot z η x (f i)) r := by
  induction r with
  | nil => rfl
  | cons u t ih =>
    rcases u with ⟨i,a⟩
    rw [combine,dot_append,dot_scale x p,ih,dot_cons]

theorem vanishes {β : Type} (f : β → Row α) (q : ∀ i, dot z η x (f i) = 0) (r : Row β) :
    dot z η x (combine f r) = 0 := by
  rw [dot_combine x p]
  induction r with
  | nil => rfl
  | cons u t ih =>
    rcases u with ⟨i,a⟩
    rw [dot_cons,q,mul_zero,ih,zero_add]

omit p
variable [DecidableEq α]

def merge (i : α) (a : Coeff) : Row α → Row α
  | [] => [(i,a)]
  | (j,b)::t => if i = j then (j,a+b)::t else (j,b)::merge i a t

def collect : Row α → Row α
  | [] => []
  | (i,a)::t => merge i a (collect t)

def check (r : Row α) : Bool := (collect r).all fun w => decide (w.2 = 0)

theorem dot_merge (i : α) (a : Coeff) (r : Row α) :
    dot z η x (merge i a r) = value z η a * x i + dot z η x r := by
  induction r with
  | nil => rfl
  | cons u t ih =>
    rcases u with ⟨j,b⟩
    rw [merge]
    split
    · next h => subst j; rw [dot_cons,dot_cons,value_add,add_mul,add_assoc]
    · rw [dot_cons,dot_cons,ih,add_left_comm]

theorem dot_collect (r : Row α) :
    dot z η x (collect r) = dot z η x r := by
  induction r with
  | nil => rfl
  | cons u t ih =>
    rcases u with ⟨j,b⟩
    rw [collect,dot_merge,ih,dot_cons]

theorem checked {r : Row α} (h : check r) : dot z η x r = 0 := by
  rw [← dot_collect]
  unfold check at h
  generalize collect r = b at *
  induction b with
  | nil => rfl
  | cons u t ih =>
    rcases u with ⟨j,b⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [h.1,ih h.2]

end Row

end CatLib.IzumiXu.Classification.Double

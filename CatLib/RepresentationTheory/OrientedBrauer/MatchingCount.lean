/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:58:35 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingBasis
public import Mathlib.Data.Fintype.BigOperators

/-! # Summing over the possible partners of a strand

Cut a row into an initial and a terminal segment. The partner of the
leading point lies in exactly one of the two segments. Within a block
of equal colors the count is the block length.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {x y : Bool} {l m : List Bool}

namespace Insert

/-- Extend the row on the right without moving the inserted point. -/
def append (r : List Bool) : ∀ {l m}, Insert x l m → Insert x (l ++ r) (m ++ r)
  | _, _, .here _ => .here _
  | _, _, .there y p => .there y (append r p)

/-- Put a common prefix before the inserted point. -/
def after (p : Insert x l m) : ∀ r : List Bool, Insert x (r ++ l) (r ++ m)
  | [] => p
  | y :: r => .there y (after p r)

end Insert

/-- Removing a point of prescribed color, retaining its original position. -/
abbrev Pick (x : Bool) (m : List Bool) := Σ l, Insert x l m

instance (x : Bool) (m : List Bool) : Fintype (Pick x m) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun p : Pick x m => p.2.partner)
    (fun p q h => Insert.eq_of_partner p.2 q.2 h))

instance matchingFintype (d : Bool → Bool) (m : List Bool) : Fintype (Matching d m) :=
  Fintype.ofFinite _

namespace Pick

/-- The possible removals from the tail after skipping the first point. -/
def skip (y : Bool) (p : Pick x m) : Pick x (y :: m) := ⟨_, .there y p.2⟩

def same (x : Bool) (m : List Bool) : Unit ⊕ Pick x m ≃ Pick x (x :: m) where
  toFun := Sum.elim (fun _ => ⟨_,.here _⟩) (skip x)
  invFun p := match p with
    | ⟨_,.here _⟩ => .inl ()
    | ⟨_,.there _ q⟩ => .inr ⟨_,q⟩
  left_inv := by rintro (_ | ⟨_,p⟩) <;> rfl
  right_inv := by rintro ⟨_,p⟩; cases p <;> rfl

def diff (h : x ≠ y) (m : List Bool) : Pick x m ≃ Pick x (y :: m) :=
  Equiv.ofBijective (skip y) <| by
    constructor
    · rintro ⟨_,p⟩ ⟨_,q⟩ e
      apply Insert.eq_of_partner
      exact Sum.inr.inj (congrArg (fun z : Pick x (y :: m) => z.2.partner) e :
        (Sum.inr p.partner : Unit ⊕ Places m) = Sum.inr q.partner)
    · rintro ⟨l,p⟩
      cases p with
      | here => exact (h rfl).elim
      | there _ q => exact ⟨⟨_,q⟩, rfl⟩

variable {k : Type*} [Field k]

theorem sum_same (f : Pick x (x :: m) → k) :
    ∑ p, f p = f ⟨_,.here _⟩ + ∑ p, f (skip x p) := by
  rw [← Equiv.sum_comp (same x m), Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

theorem sum_diff (h : x ≠ y) (f : Pick x (y :: m) → k) :
    ∑ p, f p = ∑ p, f (skip y p) :=
  (Equiv.sum_comp (diff h m) f).symm

theorem sum_nil (f : Pick x [] → k) : (∑ p, f p) = 0 := by
  have : IsEmpty (Pick x []) := ⟨by rintro ⟨_,p⟩; cases p⟩
  exact Fintype.sum_empty f

theorem sum_append (l r : List Bool) (f : Pick x (l ++ r) → k) :
    ∑ p, f p = (∑ p : Pick x l, f ⟨_,p.2.append r⟩) +
      (∑ p : Pick x r, f ⟨_,p.2.after l⟩) := by
  induction l with
  | nil => erw [sum_nil, zero_add]; rfl
  | cons y l ih =>
    by_cases e : x = y
    · subst y
      erw [sum_same (m := l ++ r) f, ih (fun p => f (skip x p)), sum_same (m := l), add_assoc]
      rfl
    · erw [sum_diff (m := l ++ r) e f, ih (fun p => f (skip y p)), sum_diff (m := l) e]
      rfl

theorem sum_replicate (n : ℕ) (f : Pick x (List.replicate (n+1) x) → k) (c : k)
    (h : ∀ p, f p = c) : (∑ p, f p) = ((n+1 : ℕ) : k) * c := by
  induction n with
  | zero =>
    erw [sum_same (m := []) f, sum_nil, h, add_zero, Nat.cast_one, one_mul]
  | succ n ih =>
    erw [sum_same (m := List.replicate (n+1) x) f,
      ih (fun p => f (skip x p)) (fun p => h _), h, Nat.cast_succ (n+1),
      add_mul, one_mul, add_comm]

theorem eq_replicate (n : ℕ) (p : Pick x (List.replicate (n+1) x)) :
    p.1 = List.replicate n x := by
  induction n with
  | zero =>
    obtain ⟨_,p⟩ := p
    cases p with
    | here => rfl
    | there _ p => cases p
  | succ n ih =>
    obtain ⟨_,p⟩ := p
    cases p with
    | here => rfl
    | there _ q => exact congrArg (x :: ·) (ih ⟨_,q⟩)

theorem no_pick (h : x ≠ y) (n : ℕ) : IsEmpty (Pick x (List.replicate n y)) := by
  induction n with
  | zero => exact ⟨by rintro ⟨_,p⟩; cases p⟩
  | succ n ih => exact ⟨fun p => ih.false ((diff h _).symm p)⟩

end Pick

namespace Matching

variable {d : Bool → Bool}

def decompose (d : Bool → Bool) (x : Bool) (l : List Bool) :
    (Σ p : Pick (d x) l, Matching d p.1) ≃ Matching d (x :: l) where
  toFun a := .pair x a.1.2 a.2
  invFun a := match a with | .pair _ p b => ⟨⟨_,p⟩,b⟩
  left_inv := by rintro ⟨⟨_,p⟩,a⟩; rfl
  right_inv := by intro a; cases a; rfl

theorem sum_cons {k : Type*} [Field k] (f : Matching d (x :: l) → k) :
    ∑ a, f a = ∑ p : Pick (d x) l, ∑ a : Matching d p.1, f (.pair x p.2 a) := by
  rw [← Equiv.sum_comp (decompose d x l), Fintype.sum_sigma]
  rfl

end Matching

end CatLib.OrientedBrauer

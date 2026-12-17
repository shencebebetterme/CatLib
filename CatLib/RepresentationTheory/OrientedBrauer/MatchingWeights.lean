/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:59:56 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingCount

/-! # Diagonal weights on matching diagrams

Divide the boundary into a variable row and a fixed suffix. A weight
is stable if adding an internal pair in the variable row does not
affect it, even after passing earlier strands that run to the suffix.
Deleting the first strand gives two terms, according to the side
containing its partner.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {d : Bool → Bool} {S T l m : List Bool} {x : Bool}

/-- Adjoin a pair in the variable row, possibly under some through strands. -/
inductive Adjoins (d : Bool → Bool) : ∀ {S l m : List Bool},
    Matching d (l ++ S) → Matching d (m ++ S) → Prop
  | first (S : List Bool) (x : Bool) {l m} (p : Insert (d x) l m)
      (a : Matching d (l ++ S)) :
      Adjoins d (S := S) (l := l) (m := x :: m) a (.pair x (p.append S) a)
  | under (x : Bool) {S T l m} (q : Insert (d x) T S)
      {a : Matching d (l ++ T)} {b : Matching d (m ++ T)} :
      Adjoins d (S := T) (l := l) (m := m) a b →
      Adjoins d (S := S) (l := x :: l) (m := x :: m)
        (.pair x (q.after l) a) (.pair x (q.after m) b)

/-- A scalar assigned to each matching, with a fixed terminal segment. -/
abbrev Weight (k : Type*) (d : Bool → Bool) (S : List Bool) :=
  ∀ l : List Bool, Matching d (l ++ S) → k

namespace Weight

def Stable (w : Weight k d S) : Prop :=
  ∀ {l m : List Bool} {a : Matching d (l ++ S)} {b : Matching d (m ++ S)},
    Adjoins d (S := S) (l := l) (m := m) a b → w l a = w m b

/-- Fix the leading strand to meet a specified point of the suffix. -/
def through (w : Weight k d S) (x : Bool) (q : Insert (d x) T S) : Weight k d T :=
  fun l a => w (x :: l) (.pair x (q.after l) a)

omit [Field k] in
theorem Stable.through {w : Weight k d S} (h : Stable w) (x : Bool)
    (q : Insert (d x) T S) : Stable (Weight.through w x q) :=
  fun e => h (.under x q e)

/-- Sum of a diagonal weight over the matching basis. -/
def total (w : Weight k d S) (l : List Bool) := ∑ a, w l a

theorem total_cons (w : Weight k d S) (h : Stable w) (x : Bool) (l : List Bool) :
    total w (x :: l) = (∑ p : Pick (d x) l, total w p.1) +
      ∑ q : Pick (d x) S, total (through w x q.2) l := by
  unfold total
  erw [Matching.sum_cons (l := l ++ S), Pick.sum_append l S]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  exact (h (.first S x p.2 a)).symm

/-- A monochrome row in a category with a form. -/
theorem total_mono (w : Weight k d S) (h : Stable w) (hx : d true = true) (n : ℕ) :
    total w (List.replicate (n+2) true) =
      ((n+1 : ℕ) : k) * total w (List.replicate n true) +
        ∑ q : Pick (d true) S, total (through w true q.2) (List.replicate (n+1) true) := by
  erw [total_cons w h true (List.replicate (n+1) true)]
  congr 1
  rw [hx]
  exact Pick.sum_replicate n _ _ (fun p => congrArg (total w) (Pick.eq_replicate n p))

/-- A positive row followed by a negative row. -/
def mixed (a b : ℕ) := List.replicate a true ++ List.replicate b false

theorem total_mixed (w : Weight k d S) (h : Stable w) (hx : d true = false) (a b : ℕ) :
    total w (mixed (a+1) (b+1)) =
      ((b+1 : ℕ) : k) * total w (mixed a b) +
        ∑ q : Pick (d true) S, total (through w true q.2) (mixed a (b+1)) := by
  erw [total_cons w h true (mixed a (b+1))]
  congr 1
  rw [hx, mixed, Pick.sum_append]
  have : IsEmpty (Pick false (List.replicate a true)) := Pick.no_pick (by decide) _
  rw [Fintype.sum_empty, zero_add]
  exact Pick.sum_replicate b _ _ (fun p =>
    congrArg (fun s => total w (List.replicate a true ++ s)) (Pick.eq_replicate b p))

end Weight
end CatLib.OrientedBrauer

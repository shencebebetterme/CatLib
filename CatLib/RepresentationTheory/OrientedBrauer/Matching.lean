/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:27:03 +08:00
-/
module

/-! # Matchings of an oriented row

Choose the partner of the first boundary point and remove that pair.
The insertion remembers the position of the partner, even if that
orientation occurs more than once. For general linear diagrams duality
reverses colors. For orthogonal and symplectic diagrams we use one
color and trivial duality.
-/

@[expose] public section
namespace CatLib.OrientedBrauer

/-- Insert x into a row. The input and output rows are both indexed. -/
inductive Insert (x : Bool) : List Bool → List Bool → Type
  | here (l : List Bool) : Insert x l (x :: l)
  | there (y : Bool) {l m} (p : Insert x l m) : Insert x (y :: l) (y :: m)

/-- A perfect matching with partner colors prescribed by d. -/
inductive Matching (d : Bool → Bool) : List Bool → Type
  | nil : Matching d []
  | pair (x : Bool) {l m} (p : Insert (d x) l m) (a : Matching d l) :
      Matching d (x :: m)

namespace Insert
variable {x : Bool} {l m : List Bool}

/-- Index of the inserted endpoint, counting from the left. -/
def index : ∀ {a b}, Insert x a b → Nat
  | _, _, .here _ => 0
  | _, _, .there _ p => p.index + 1

theorem length (p : Insert x l m) : m.length = l.length + 1 := by
  induction p with
  | here => rfl
  | there _ _ h => simp [h]

theorem index_lt (p : Insert x l m) : p.index < m.length := by
  induction p with
  | here => exact Nat.zero_lt_succ _
  | there _ _ h => exact Nat.succ_lt_succ h

end Insert
end CatLib.OrientedBrauer

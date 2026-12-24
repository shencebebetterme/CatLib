/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:38:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Juxtaposition

/-! # The two block crossing formulas in a finite Artin group

Positive crossings of two blocks are products of crossings with one
strand. The two hexagons amount to splitting either rectangle of
crossings into two. Only commutation at a distance is needed for this.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {n N i k : ℕ}

/-- Move one strand on the right across `a` strands to its left. -/
def row (n i : ℕ) : ℕ → GroupOn n
  | 0 => 1
  | a+1 => row n (i+1) a * adjacent n i

/-- Move `b` right strands across `a` left strands in a group of size `n`,
leaving `i` strands on the right stationary. -/
def block (n i a : ℕ) : ℕ → GroupOn n
  | 0 => 1
  | b+1 => row n i a * block n (i+1) a b

@[simp] theorem block_zero_left (n i b : ℕ) : block n i 0 b = 1 := by
  induction b generalizing i <;> simp_all [block, row]

@[simp] theorem block_zero_right (n i a : ℕ) : block n i a 0 = 1 := rfl

theorem block_one_right (n i a : ℕ) : block n i a 1 = row n i a := by
  rw [block, block_zero_right, mul_one]

theorem block_one_left (n i b : ℕ) :
    block n i 1 (b+1) = adjacent n i * block n (i+1) 1 b := by
  rw [block, row, row, one_mul]

theorem block_single (n i : ℕ) : block n i 1 1 = adjacent n i := by
  rw [block_one_left, block_zero_right, mul_one]

theorem insert_row (h : k + n ≤ N) (a : ℕ) (ha : i+a < n) :
    insert N k n (row n i a) = row N (k+i) a := by
  induction a generalizing i with
  | zero => rw [row, map_one, row]
  | succ a ih =>
    rw [row, map_mul, ih (by omega), insert_adjacent h _ (by omega), row, Nat.add_assoc]

theorem insert_block (h : k + n ≤ N) (a b : ℕ) (hab : i+a+b ≤ n) :
    insert N k n (block n i a b) = block N (k+i) a b := by
  induction b generalizing i with
  | zero => rw [block, map_one, block]
  | succ b ih =>
    rw [block, map_mul, insert_row h _ (by omega), ih (by omega), block, Nat.add_assoc]

/-- A useful locality test for a whole block crossing. -/
theorem commute_block {x : GroupOn n} {a b : ℕ}
    (h : ∀ j, i ≤ j → j+1 < i+a+b → Commute x (adjacent n j)) :
    Commute x (block n i a b) := by
  have aux (i a : ℕ) (h : ∀ j, i ≤ j → j < i+a → Commute x (adjacent n j)) :
      Commute x (row n i a) := by
    induction a generalizing i with
    | zero => rw [row]; exact .one_right _
    | succ a ih =>
      rw [row]
      exact (ih _ fun j l r => h j (by omega) (by omega)).mul_right (h i le_rfl (by omega))
  induction b generalizing i with
  | zero => rw [block]; exact .one_right _
  | succ b ih =>
    rw [block]
    exact (aux _ _ fun j l r => h j l (by omega)).mul_right
      (ih fun j l r => h j (by omega) (by omega))

theorem row_add (n i a b : ℕ) : row n i (a+b) = row n (i+b) a * row n i b := by
  induction b generalizing i with
  | zero => simp [row]
  | succ b ih =>
    rw [Nat.add_succ, row, ih, row.eq_2 n i b, mul_assoc,
      show i+1+b = i+(b+1) by omega]

/-- The reverse hexagon. -/
theorem block_add_left (n i a b c : ℕ) :
    block n i (a+b) c = block n (i+b) a c * block n i b c := by
  induction c generalizing i with
  | zero => simp
  | succ c ih =>
    have far : Commute (row n i b) (block n (i+b+1) a c) := by
      rw [← block_one_right]
      apply commute_block
      intro k hk _
      symm
      apply commute_block
      intro j _ hj
      exact adjacent_far n j k (by omega) |>.symm
    rw [block, row_add, ih, block.eq_2 n (i+b) a c, block.eq_2 n i b c, show i+1+b = i+b+1 by omega]
    simp only [mul_assoc]
    rw [← mul_assoc (row n i b), far.eq, mul_assoc]

/-- The forward hexagon. -/
theorem block_add_right (n i a b c : ℕ) :
    block n i a (b+c) = block n i a c * block n (i+c) a b := by
  induction c generalizing i with
  | zero => simp
  | succ c ih =>
    rw [Nat.add_succ, block, ih, block.eq_2 n i a c, mul_assoc, show i+1+c = i+(c+1) by omega]

end CatLib.ArtinBraid

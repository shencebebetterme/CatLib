/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:35:09 +08:00
-/
module

public import CatLib.Models.RankFive.Tables
public import CatLib.NumberTheory.Cyclotomic24.Sparse

/-! # Tetrahedral coefficients for the rank-five model of dimension 24

We use the unitary solution of Zhengwei Liu, Sébastien Palcoux and Yunxiang
Ren, *Classification of Grothendieck rings of complex fusion categories
of multiplicity one up to rank six*, arXiv:2010.10264, §§4.1, 4.4, with
ε = 1. The table gives six times the tetrahedral values in their one-line
notation. Two of the 32 representatives vanish. All category axioms are
verified independently over exact integer coordinates.
-/

@[expose] public section
namespace CatLib.RankFive.Lpr24
open Cyclotomic24

abbrev Label := Fin 5
abbrev multiplicity := RankFive.table .lpr24
abbrev dual := RankFive.dual .lpr24

def integer (a b : ℤ) : Sparse := .term .one a b
def rootThree (a b : ℤ) : Sparse := .term .three a b

def scale : Sparse := integer 6 0

@[simp] theorem value_scale : Sparse.val scale = 6 := by
  norm_num [scale, integer, Radical.basis]

/-- The six digits are labels in the order used in the published table. -/
def representative : ℕ → Sparse
  | 122212 => integer 3 0
  | 122222 => integer (-3) 0
  | 122334 => rootThree 1 (-1)
  | 122344 => rootThree 1 (-1)
  | 133324 => integer (-2) 0
  | 133334 => integer (-2) 0
  | 133413 => integer 2 0
  | 133423 => integer 0 (-2)
  | 133433 => integer 2 0
  | 222333 => rootThree (-1) 0
  | 222334 => rootThree 1 0
  | 222344 => rootThree (-1) 0
  | 222444 => rootThree 1 0
  | 233324 => integer (-2) 0
  | 233333 => rootThree (-1) 0
  | 233334 => integer 1 0
  | 233343 => rootThree 0 1
  | 233423 => integer 2 0
  | 233433 => integer 0 (-1)
  | 233434 => rootThree 0 (-1)
  | 233444 => rootThree 1 0
  | 234323 => integer 2 0
  | 234333 => integer (-1) 0
  | 234434 => integer 1 0
  | 234444 => integer 1 0
  | 243434 => integer (-1) 0
  | 333333 => integer (-1) 0
  | 333334 => integer 0 (-1)
  | 333444 => integer 1 0
  | 334333 => integer 0 (-1)
  | _ => 0

/-- The directed edges 01, 12, 23, 03, 02, 13 are a, b, c, d, x, y
respectively. Reversing an edge replaces a label by its dual. -/
def code (a b c d x y : Label) : ℕ :=
  100000*a.val + 10000*b.val + 1000*(dual x).val + 100*y.val + 10*c.val + d.val

/-- Cyclically permute the first three vertices. -/
def rotations (a b c d x y : Label) : ℕ :=
  min (code a b c d x y) (min (code b (dual x) d y (dual a) c)
    (code (dual x) a y c (dual b) d))

/-- The four double-transposition cosets give all twelve rotations. -/
def oriented (a b c d x y : Label) : ℕ :=
  min (min (rotations a b c d x y) (rotations (dual a) d (dual c) b y x))
    (min (rotations c (dual d) a (dual b) (dual x) (dual y))
      (rotations (dual c) (dual b) (dual a) (dual d) (dual y) (dual x)))

/-- Reflection exchanges vertices 0 and 1 and conjugates the coefficient. -/
def tetrahedron (a b c d x y : Label) : Sparse :=
  let u := oriented a b c d x y
  let v := oriented (dual a) x c y b d
  if u ≤ v then representative u else Sparse.conj (representative v)

end CatLib.RankFive.Lpr24

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:35:49 +08:00
-/
module

public import CatLib.Models.RankFive.Lpr24.Dimension
public import CatLib.Models.RankFive.Lpr24.Coefficients
public import CatLib.FusionCategory.FusionMultiplicity.IntegerSymbols

/-! # Unitary recoupling for the non-self-dual rank-five table

The matrix entry is the tetrahedral value multiplied by the square
roots of the two intermediate dimensions. A tetrahedron incident
with the tensor unit instead uses its canonical normalization.
-/

@[expose] public section
namespace CatLib.RankFive.Lpr24
open FusionMultiplicity Cyclotomic24

def sqrtDim (a : Label) : Sparse :=
  match dimension a with
  | 2 => .term .two 1 0
  | 3 => .term .three 1 0
  | _ => .term .one 1 0

/-- Six divided by the square root of the product of two dimensions. -/
def unitEdge (a b : Label) : Sparse :=
  match dimension a * dimension b with
  | 1 => integer 6 0
  | 2 => .term .two 3 0
  | 3 => rootThree 2 0
  | 4 => integer 3 0
  | 6 => .term .six 1 0
  | _ => integer 2 0

def entry (a b c d x y : Label) : Sparse :=
  if a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 then scale
  else
    let k := Sparse.multiply (sqrtDim x) (sqrtDim y)
    let z : Sparse :=
      if x = 0 then unitEdge a c
      else if y = 0 then unitEdge a b
      else tetrahedron a b c d x y
    Sparse.multiply k z

/-- Each supported channel has exactly one slot. -/
def symbols : IntegerSymbols 5 Sparse where
  multiplicity := multiplicity
  scale := scale
  times := Sparse.multiply
  numerator a b c d x _ _ y _ _ := entry a b c d x y
  inverseNumerator a b c d x _ _ y _ _ := Sparse.conj (entry a b c d x y)

theorem evaluation : symbols.Evaluation Sparse.val (6 : ℂ) :=
  ⟨Sparse.val_zero, Sparse.val_add, Sparse.val_multiply, value_scale, by norm_num⟩

end CatLib.RankFive.Lpr24

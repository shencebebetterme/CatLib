/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:09:42 +08:00
-/
module

public import CatLib.Classification.RankFour.Signs

/-! # An integral third-moment test before computing the spectral polynomial -/

@[expose] public section
namespace CatLib.RankFour

/-- Squared norm of the vector of coefficients in the third-moment bound. -/
def Parameters.thirdWeightNorm (P : Parameters) : ℤ :=
  100+(8+2*P.a)^2+(8+2*P.g)^2+(8+2*P.j)^2

namespace Parameters

/-- Compute the squared tensor norm, collecting repeated coefficients. -/
def normByEntries (p : Parameters) : ℤ :=
  10+p.a^2+p.g^2+p.j^2+6*p.e^2+3*(p.b^2+p.c^2+p.d^2+p.f^2+p.h^2+p.i^2)

theorem normByEntries_eq (p : Parameters) : p.normByEntries = p.squaredNorm := by
  simp [normByEntries, squaredNorm, tensor, selfDualTable, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- The three non-Perron codegrees sum to at most 27 in the large
branch. In the small branch the squared norm is less than 4·178. -/
def traceTest (P : Parameters) : Bool :=
  let L := P.normByEntries - 27
  decide (L < 685 ∨ (L < 3600 ∧ (2*L-40)^2 ≤ P.thirdWeightNorm*L))

end Parameters
end CatLib.RankFour

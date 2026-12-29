/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.ThirdMomentTest
public import CatLib.Classification.RankFour.Census.Gram
public import CatLib.Classification.RankFour.Census.Polynomial

/-! # A third-moment test on a self-dual rank-four table

An integer test point near the largest eigenvalue of the Casimir matrix
is obtained from the ratio of its third and second power sums. Only the
sign of the characteristic polynomial certifies the lower bound. The
inequalities clear denominators before testing the scalar moment bound.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §§5–6 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.Census

/-- The four primitive Table 1 rules, the first quadratic candidate and
six tables excluded by formal codegrees, in canonical order. -/
def shortCandidates : List Parameters :=
  [⟨0,0,1,0,1,1,1,0,1,2⟩, ⟨0,0,1,1,1,0,1,1,1,1⟩, ⟨0,0,1,1,1,1,1,1,2,2⟩,
   ⟨0,0,1,1,1,2,1,1,3,5⟩, ⟨0,0,1,1,1,3,1,1,4,10⟩, ⟨0,1,1,1,1,2,0,2,2,3⟩,
   ⟨1,0,0,0,1,1,1,0,1,1⟩, ⟨1,0,0,0,1,1,1,1,2,3⟩, ⟨1,0,0,0,1,1,1,2,3,5⟩,
   ⟨1,0,0,0,1,1,2,3,5,8⟩, ⟨1,1,2,2,2,2,2,2,3,3⟩]

/-- A trial lower bound for the largest eigenvalue. -/
def Coefficients.trial (q : Coefficients) : ℤ :=
  (-q.cubic^3 + 3*q.cubic*q.quadratic - 3*q.linear) / (q.cubic^2-2*q.quadratic)

/-- Test the third moment without factoring the polynomial or computing
any roots. True means that this test has not ruled out the table. -/
def perronTest (P : Parameters) : Bool :=
  let q := coefficients (gramEntries P)
  let L := q.trial
  let den := q.constant^2
  let num := q.linear^2 - 2*q.quadratic*q.constant
  let gap := (36*num - 10*den)*L - 16*den
  let T := P.thirdWeightNorm
  !(decide (0 < L ∧ q.evalInt L ≤ 0 ∧ 0 < den ∧ 0 < gap ∧ T*L*den^2 < gap^2))

end CatLib.RankFour.Census

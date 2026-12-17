/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuarticProfileWindows
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuarticProfileWindows
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuarticProfileGram
public meta import CatLib.Classification.RankFour.QuarticWeightedMoments
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Casimir

/-! # The six quartic profiles in the revised rank-four proof

The polynomial, moment and root-window loops use integer or rational
arithmetic. The positive Gram determinant of the weighted trace pairing
is the index square used in the paper.
-/

@[expose] public section
namespace Papers.Rank4.QuarticProfiles
open CatLib.RankFour.QuarticDescent

/-- Integers from one through the specified upper bound. -/
def positiveRange (n : ℕ) : List ℤ := (List.range n).map fun j => (j:ℤ)+1

def irreducibilityTest (P : RatioPolynomial) : Bool :=
  (positiveRange P.t.toNat).all (fun a => decide (poly P a≠0)) &&
    (positiveRange P.h.toNat).all fun b =>
      !(b ∣ P.h) || (positiveRange P.t.toNat).all fun a =>
        let d := P.h/b
        let c := P.t-a
        decide (b+d+a*c ≠ P.s ∨ a*d+b*c ≠ P.k)

/-- A partition with integral pair product sum. The last two inequalities
are positivity of the sum and product of the squared root differences. -/
def pairTest (P : RatioPolynomial) (z : ℤ) : Bool :=
  decide (0≤P.t^2-4*P.s+4*z ∧ 0≤z^2-4*P.h ∧
    (P.t*z-2*P.k)^2=(P.t^2-4*P.s+4*z)*(z^2-4*P.h) ∧
    0<P.t^2-2*P.s-2*z ∧ 0<P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h)

def polynomialTest (P : RatioPolynomial) : Bool :=
  decide (P.h ∣ P.t^4 ∧ P.h^2 ∣ P.s^4 ∧ P.h^3 ∣ P.k^4) &&
    decide (P.t<4 ∨ P.s-3*P.t+6<0 ∨ P.k-2*P.s+3*P.t-4<0 ∨ P.h-P.k+P.s-P.t+1<0) &&
    (positiveRange P.s.toNat).any (pairTest P) && irreducibilityTest P

def polynomials : List RatioPolynomial := do
  let t ← positiveRange 13
  let u ← positiveRange ((t^2/16).toNat)
  let s ← positiveRange ((3*t^2/8).toNat)
  let k ← positiveRange ((t^3/16).toNat)
  let P : RatioPolynomial := ⟨t,s,k,u^2⟩
  if 5≤t ∧ polynomialTest P then [P] else []

structure Profile where
  P : RatioPolynomial
  m₂ : ℤ
  m₃ : ℤ
  deriving DecidableEq

def normTest (P : RatioPolynomial) (m₂ m₃ : ℤ) : Bool :=
  let d := det4 (ordinary P)
  let r := det4 (weighted P m₂ m₃)
  decide (0<r ∧ IsSquare r ∧ r*P.h ∣ d)

def momentPairs (P : RatioPolynomial) : List Profile := do
  let m₂ ← positiveRange P.t.toNat
  let m₃ ← positiveRange ((P.t*m₂).toNat)
  if (2≤m₂ ∧ m₂<P.t ∧ m₂^2≤m₃ ∧ m₃<P.t*m₂ ∧ normTest P m₂ m₃) then [⟨P,m₂,m₃⟩] else []

def bisect (P : RatioPolynomial) : ℕ → Window → Window
  | 0,I => I
  | n+1,I =>
    let m := (I.lo+I.hi)/2
    let L : Window := ⟨I.lo,m⟩
    bisect P n (if crosses P L then L else ⟨m,I.hi⟩)

def windows (P : RatioPolynomial) : List Window := do
  let i ← List.range (32*P.t.toNat)
  let I : Window := ⟨(i:ℚ)/32,((i:ℚ)+1)/32⟩
  guard (crosses P I)
  return bisect P 24 I

def survivingProfiles : List Profile := do
  let P ← polynomials
  let W := windows P
  let r ← momentPairs P
  if compatible P r.m₂ r.m₃ W then [r] else []

def six : List Profile :=
  [⟨⟨8,16,8,1⟩,3,14⟩,⟨⟨10,21,10,1⟩,4,27⟩,⟨⟨12,20,9,1⟩,5,47⟩,
    ⟨⟨12,26,12,1⟩,5,44⟩,⟨⟨12,28,12,1⟩,3,18⟩,⟨⟨13,36,13,1⟩,5,39⟩]

/-- Exact counts before and after the index and norm divisibility tests. -/
theorem census_counts : polynomials.length=131 ∧ (polynomials.flatMap momentPairs).length=433 := by
  native_decide

/-- The surviving profiles, in trace and coefficient order. -/
theorem census_six : survivingProfiles=six := by native_decide

/-- All six exact rational traces and their common lower bound. -/
theorem six_traces :
    six.map (fun r => traceSq r.P r.m₂ r.m₃)=[11/17,197/258,69/109,171/208,19/30,17/24] ∧
    six.all (fun r => decide (69/109≤traceSq r.P r.m₂ r.m₃))=true := by native_decide

end Papers.Rank4.QuarticProfiles

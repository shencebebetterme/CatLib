/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticProfileWindows

/-! # The six quartic profiles in the revised rank-four proof

The polynomial, moment and root-window loops use exact arithmetic.
The pair discriminant leaves at most two choices for the third coefficient.
Dyadic bisection only proposes windows. Every proposed window is tested
again for sign change and weight compatibility in the kernel.
The positive Gram determinant of the weighted trace pairing
is the index square used in the paper.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.QuarticProfiles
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

/-- The restriction on the norm to be a divisor of the fourth
power of the trace can already be applied before choosing a pair. -/
def polynomialTest (P : RatioPolynomial) : Bool :=
  decide (P.h^2 ∣ P.s^4 ∧ P.h^3 ∣ P.k^4) &&
    decide (P.t<4 ∨ P.s-3*P.t+6<0 ∨ P.k-2*P.s+3*P.t-4<0 ∨ P.h-P.k+P.s-P.t+1<0) &&
    irreducibilityTest P

/-- For a Galois-invariant partition the signed difference of products
and sums fixes the third coefficient up to the choice of sign. -/
def pairCandidates (t s z h : ℤ) : List ℤ :=
  let d := (t^2-4*s+4*z)*(z^2-4*h)
  let u := Int.sqrt d
  if u^2=d then [(t*z-u)/2,(t*z+u)/2] else []

/-- Enumerate a single trace. A Klein four action can yield several
invariant partitions, so a polynomial is retained only once. -/
def polynomialsAt (t : ℤ) : List RatioPolynomial :=
  (do
    let u ← (positiveRange ((t^2/16).toNat)).filter fun u => decide (u^2 ∣ t^4)
    let h := u^2
    let z ← positiveRange ((t^2/4).toNat)
    let v ← positiveRange ((min (3*t^2/8-z) (t^2/4)).toNat)
    let s := z+v
    let k ← pairCandidates t s z h
    let P : RatioPolynomial := ⟨t,s,k,h⟩
    if 0<k ∧ 16*k≤t^3 ∧ pairTest P z ∧ polynomialTest P then [P] else []).dedup.insertionSort (fun P Q => P.s ≤ Q.s)

def polynomials : List RatioPolynomial :=
  ((positiveRange 13).filter fun t => decide (5≤t)).flatMap polynomialsAt

structure Profile where
  P : RatioPolynomial
  m₂ : ℤ
  m₃ : ℤ
  deriving DecidableEq

/-- After eliminating the first row and column, the weighted Hankel
determinant is a three-by-three determinant. Evaluating this expression
avoids constructing a matrix for each pair of integers. -/
def indexDet (P : RatioPolynomial) (m n : ℤ) : ℤ :=
  let a := P.t*n-P.s*m+P.k-P.h
  let b := P.t*a-P.s*n+P.k*m-P.h
  let c := P.t*b-P.s*a+P.k*n-P.h*m
  let u := m-1
  let v := n-m
  let w := a-n
  let A := a-m*m
  let B := b-m*n
  let C := c-n*n
  u*(A*C-B*B) + 2*v*w*B - A*w*w - C*v*v

private theorem schur (m n a b c : ℤ) :
    det4 (gram ![1,1,m,n,a,b,c]) =
      (m-1)*((a-m*m)*(c-n*n)-(b-m*n)*(b-m*n)) + 2*(n-m)*(a-n)*(b-m*n) -
        (a-m*m)*(a-n)*(a-n) - (c-n*n)*(n-m)*(n-m) := by
  change 1*(m*(a*c-b*b)-n*(n*c-b*a)+a*(n*b-a*a)) -
    1*(1*(a*c-b*b)-n*(m*c-b*n)+a*(m*b-a*n)) +
    m*(1*(n*c-b*a)-m*(m*c-b*n)+a*(m*a-n*n)) -
    n*(1*(n*b-a*a)-m*(m*b-a*n)+n*(m*a-n*n)) = _
  ring

theorem indexDet_eq (P : RatioPolynomial) (m n : ℤ) :
    indexDet P m n = det4 (weighted P m n) := by
  let a := P.t*n-P.s*m+P.k-P.h
  let b := P.t*a-P.s*n+P.k*m-P.h
  let c := P.t*b-P.s*a+P.k*n-P.h*m
  have eq : weighted P m n=gram ![1,1,m,n,a,b,c] := by
    simp [weighted,moments,a,b,c]
  rw [eq,schur];rfl

def normTest (P : RatioPolynomial) (m₂ m₃ : ℤ) : Bool :=
  let d := det4 (ordinary P)
  let r := indexDet P m₂ m₃
  decide (0<r ∧ r*P.h ∣ d ∧ IsSquare r)

def momentPairs (P : RatioPolynomial) : List Profile := do
  let m₂ ← (positiveRange (P.t-1).toNat).filter fun i => decide (2 ≤ i)
  let i ← List.range (P.t*m₂-m₂^2).toNat
  let m₃ := m₂^2+i
  if normTest P m₂ m₃ then [⟨P,m₂,m₃⟩] else []

/-- The sign of the quartic at an integer multiple of 2⁻²⁹,
computed without normalization of rational numbers. -/
def signAt (P : RatioPolynomial) (a : ℕ) : Bool :=
  let d : ℕ := 536870912
  decide ((a*a+P.s.toNat*d*d)*a*a+P.h.toNat*d^4 < (P.t.toNat*a*a+P.k.toNat*d*d)*a*d)

def bisect (P : RatioPolynomial) (left : Bool) : ℕ → ℕ → ℕ → Window
  | 0,a,b => ⟨a/536870912,b/536870912⟩
  | n+1,a,b =>
    let m := (a+b)/2
    if signAt P m = left then bisect P left n m b else bisect P left n a m

def windows (P : RatioPolynomial) : List Window := do
  let i ← List.range (32*P.t.toNat)
  let a := i*16777216
  let b := a+16777216
  if signAt P a = signAt P b then [] else [bisect P (signAt P a) 24 a b]

def survivors (P : RatioPolynomial) : List Profile :=
  let W := windows P
  (momentPairs P).filter fun r => compatible P r.m₂ r.m₃ W

def survivingProfiles : List Profile := polynomials.flatMap survivors

def six : List Profile :=
  [⟨⟨8,16,8,1⟩,3,14⟩,⟨⟨10,21,10,1⟩,4,27⟩,⟨⟨12,20,9,1⟩,5,47⟩,
    ⟨⟨12,26,12,1⟩,5,44⟩,⟨⟨12,28,12,1⟩,3,18⟩,⟨⟨13,36,13,1⟩,5,39⟩]

/-- The numbers of polynomials and of possible pairs of moments, and
the surviving profiles. Counts are checked with the profiles so that
each branch only needs to be evaluated once. -/
def census (L : List RatioPolynomial) : ℕ × ℕ × List Profile :=
  (L.length,(L.flatMap momentPairs).length,L.flatMap survivors)

theorem census_append (L M : List RatioPolynomial) (a b c d : ℕ) (R S : List Profile)
    (left : census L=(a,b,R)) (right : census M=(c,d,S)) :
    census (L++M)=(a+c,b+d,R++S) := by
  simp only [census,Prod.mk.injEq] at left right
  simp only [census,List.length_append,List.flatMap_append,left.1,left.2.1,left.2.2,
    right.1,right.2.1,right.2.2]

end CatLib.RankFour.QuarticProfiles
